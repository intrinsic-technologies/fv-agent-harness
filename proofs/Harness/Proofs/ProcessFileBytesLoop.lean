import Harness.Proofs.ProcessFileBytesPrefix
import Kernel.Proofs.ChildVectorCopy
import Kernel.Proofs.ProcessPipeVectorFileLog
import Kernel.Proofs.ProcessFilesPool
import Kernel.Proofs.ProcessFilesReadValue
import Kernel.Proofs.ProcessPipeFreshDispatch
import Harness.Proofs.ProcessPinned

namespace Harness.Proofs.ProcessToolFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Layout Kernel.Spec.Guarantees
open Kernel.Spec.Execution (SignalSchedule)
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct Kernel.Proofs.Direct.ProcessFileBytes
open Kernel.Proofs.Direct.ProcessFiles Kernel.Proofs.Direct.ProcessPipeVector
open Kernel.Proofs.Direct.ChildVector
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open SlotModel.DwordCompare.Write (appendFlag filePos count)
open SlotModel.SysSeek (ReadByte)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {x a b c : PlatformState}
  {p : Slot} {o : Files.Description} {u : Files.Inode}

private theorem betweenElements (hw : valid w) (p : Slot) {m n : Ram}
    (fr : Frame (ProcessPipeVector.Outside w) m n) :
    Frame ReadByte m n ∧ Frame c6iMetalLayout.ramfsPool.contains m n ∧
    Frame (c6iMetalLayout.slotRange p).contains m n ∧
    Frame (c6iMetalLayout.slotTables p).contains m n := by
  refine ⟨fr.mono ?_,fr.mono ?_,fr.mono ?_,fr.mono ?_⟩
  · intro q h
    refine ⟨Inputs.stable hw (ReadByte.input h),fun bad => ?_⟩
    have low := bad.1
    rcases h with table | rows
    · have := (FsRun.TableBytes.records table).2
      omega
    have := rows.2
    omega
  · intro q h
    refine ⟨(poolOutside hw h).1,fun bad => ?_⟩
    have low : 0x100000000 ≤ q.toNat := h.1
    have := bad.2
    omega
  · intro q h
    refine ⟨(SlotModel.NanoTime.slot_outside hw p q h).1,fun bad => ?_⟩
    have low := (UserState.slot_high h).1
    have := bad.2
    omega
  intro q h
  refine ⟨Inputs.stable hw (Inputs.tables (UserState.PageReads.slot h).1),fun bad => ?_⟩
  have low := (UserState.slot_tables h).1
  have := bad.2
  omega

private theorem nextPair {pre rest : List Iovec} {k : Nat}
    {prev d f : PlatformState}
    (orig : Original p x a)
    (table : Table x p (pre ++ rest))
    (packed : Packed c.cpu.external (0x123fda0 + 64) (pre ++ rest))
    (idx : pre.length = k)
    (element : Element (fun _ _ => WriteLeaf.Splice) w e p o 0x123fda0 a c k prev d f) :
    ∃ post, rest = ((view d).regs[2],(view d).regs[1]) :: post := by
  have lt := element.lt
  rw [orig.len,← table.count] at lt
  cases rest with
  | nil =>
    rw [List.append_nil,idx] at lt
    exact (Nat.lt_irrefl _ lt).elim
  | cons head tail =>
    have pair := packed k lt
    simp only [List.getElem_append_right (show pre.length ≤ k by omega),
      show k - pre.length = 0 by omega,List.getElem_cons_zero] at pair
    refine ⟨tail,?_⟩
    rw [element.base,element.len,← pair] <;> rfl

private theorem nonnegativeCount {v : Addr} (ok : v.msb = false) :
    0 ≤ v.toInt := by
  rw [BitVec.msb_eq_toInt,decide_eq_false_iff_not] at ok
  exact Int.not_lt.mp ok

private theorem addCount {acc v : Addr} {k : Nat}
    (bound : acc.toNat ≤ k * 4096) (index : k < 16) (fit : v.toNat ≤ 4096) :
    (acc + v).toNat = acc.toNat + v.toNat := by
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]

private theorem earlierPrefix {k : Nat} {acc : Addr} {prev : PlatformState}
    (hw : valid w) (orig : Original p x a)
    (held : Files.File x p x.cpu.GPR[7].toNat o u)
    (fs : RamfsInv FsRun.poolWords x.cpu.external)
    (initial : WriteLeaf.Blocks x.cpu.external)
    (rows : Frame ReadByte x.cpu.external a.cpu.external)
    (pages : Frame c6iMetalLayout.ramfsPool.contains x.cpu.external a.cpu.external)
    (copy : Copied w p 0x123fda0 a c)
    (earlier : Earlier (fun _ _ => WriteLeaf.Splice) w e p o 0x123fda0 a c k acc prev) :
    ∀ next : PlatformState, Frame (ProcessPipeVector.Outside w) prev.cpu.external next.cpu.external →
    ∃ pre rest : List Iovec,
      Table x p (pre ++ rest) ∧ Packed c.cpu.external (0x123fda0 + 64) (pre ++ rest) ∧
      pre.length = k ∧ Full pre ∧ acc.toNat = doneBytes pre ∧
      VectorPrefix x p o u acc.toNat (Files.contents next.cpu.external u) ∧
      Files.File next p x.cpu.GPR[7].toNat o u ∧
      (appendFlag next.cpu.external o = 0 ↔ Files.flags x.cpu.external o &&& 0x400 = 0) ∧
      (filePos next.cpu.external o).toNat = start x o u + acc.toNat ∧
      WriteLeaf.Blocks next.cpu.external ∧
      Frame (c6iMetalLayout.slotRange p).contains x.cpu.external next.cpu.external ∧
      Frame (c6iMetalLayout.slotTables p).contains x.cpu.external next.cpu.external := by
  induction earlier with
  | start =>
    intro next frame
    obtain ⟨y,z,hit,bulk,ok,kept⟩ := copy.table
    obtain ⟨entries,table,packed⟩ :=
      retainedTable orig copy.caller copy.env copy.small hit bulk ok kept
    obtain ⟨records,pool,slots,tables⟩ := betweenElements hw p (copy.frame.trans frame)
    have data := rows.trans records
    have metadata : Frame FsRun.Metadata x.cpu.external next.cpu.external :=
      data.mono fun _ hp => .inl (.inl hp)
    refine ⟨[],entries,table,packed,rfl,fun _ h => by contradiction,rfl,?_,
      file_frame (data.mono fun _ h => .inl h) held,WriteLeaf.appendAt data o,?_,
      initial.moved fs ⟨_,.refl _,.unchanged metadata⟩,
      (orig.kept.mono fun _ hp => .inl hp).trans slots,
      (UserState.slot_frame orig.kept).trans tables⟩
    · rw [contents_frame fs (rowMeta data) (pages.trans pool) u]
      exact VectorPrefix.initial x p o u
    rw [WriteLeaf.baseAt data held]
    by_cases mode : Files.flags x.cpu.external o &&& 0x400 = 0 <;>
      simp [WriteLeaf.base,start,mode]
  | @next k acc prev d f prior element ok ge ih =>
    intro next after
    obtain ⟨pre,rest,table,packed,idx,full,total,old,file,mode,pos,blocks,slots,tables⟩ :=
      ih d element.frame
    obtain ⟨post,rfl⟩ := nextPair orig table packed idx element
    obtain ⟨z,res,mt,stable⟩ := element.result.2.2.2.2.2.2
    have frame : Frame (ProcessPipeVector.Outside w) z.ram next.cpu.external :=
      (stable.mono fun _ hp => hp.1).trans after
    obtain ⟨records,pool,slotStep,tableStep⟩ := betweenElements hw p frame
    have ax : (view f).regs[0] = z.regs[0] := congrArg (·[0]) mt.regs
    rw [ax] at ok ge ⊢
    have step := old.advance (last := next) element.src file mode pos blocks orig.tree slots tables
      (fun fit bytes => vectorElement (pre := pre) (post := post) (base := (view d).regs[2])
        (len := (view d).regs[1]) table.count table.small
        table.copied full total fit bytes) res (nonnegativeCount ok) records pool slotStep tableStep
    have fit := step.1
    unfold count at fit
    have len : z.regs[0].toNat = (view d).regs[1].toNat := by omega
    have small : (view d).regs[1].toNat ≤ 4096 := by omega
    have bound : acc.toNat ≤ k * 4096 := by rw [total,← idx]; exact full.bound
    have index := Nat.lt_of_lt_of_le element.lt copy.small
    rw [addCount bound index (show z.regs[0].toNat ≤ 4096 by omega)]
    refine ⟨pre ++ [((view d).regs[2],(view d).regs[1])],post,?_,?_,?_,
      full.step small,?_,step.2⟩
    · simpa only [List.append_assoc,List.cons_append,List.nil_append] using table
    · simpa only [List.append_assoc,List.cons_append,List.nil_append] using packed
    · simp only [List.length_append,List.length_cons,List.length_nil,idx]
    rw [doneBytes_step,total,len]

private theorem prefixOfVectorLog {sig : SignalSchedule} {j t : Nat}
    (hw : valid w) (orig : Original p x a)
    (held : Files.File x p x.cpu.GPR[7].toNat o u)
    (fs : RamfsInv FsRun.poolWords x.cpu.external)
    (initial : WriteLeaf.Blocks x.cpu.external)
    (rows : Frame ReadByte x.cpu.external a.cpu.external)
    (pages : Frame c6iMetalLayout.ramfsPool.contains x.cpu.external a.cpu.external)
    (log : Payload (fun _ _ => WriteLeaf.Splice) w e sig p o j a t b)
    (positive : 0 < (view b).regs[0].toInt) :
    VectorPrefix x p o u (view b).regs[0].toNat (Files.contents b.cpu.external u) := by
  obtain ⟨c,k,acc,prev,d,f,copy,earlier,bound,element,answer,after⟩ := log positive
  obtain ⟨pre,rest,table,packed,idx,full,total,old,file,mode,pos,blocks,slots,tables⟩ :=
    earlierPrefix hw orig held fs initial rows pages copy earlier d element.frame
  obtain ⟨post,rfl⟩ := nextPair orig table packed idx element
  obtain ⟨z,res,mt,stable⟩ := element.result.2.2.2.2.2.2
  have frame : Frame (ProcessPipeVector.Outside w) z.ram b.cpu.external :=
    (stable.mono fun _ hp => hp.1).trans after
  obtain ⟨records,pool,slotStep,tableStep⟩ := betweenElements hw p frame
  have ax : (view f).regs[0] = z.regs[0] := congrArg (·[0]) mt.regs
  rw [answer,ax,finishValue] at positive ⊢
  by_cases sign : z.regs[0].msb = true
  · rw [ite_eq_left sign,SlotModel.VectorIO.pick] at positive ⊢
    rw [BitVec.msb_eq_toInt,decide_eq_true_eq] at sign
    have ne : acc ≠ 0 := by
      intro zero
      rw [ite_eq_left zero] at positive
      exact (Int.not_lt.mpr (Int.le_of_lt sign)) positive
    rw [ite_eq_right ne]
    exact old.failed element.src blocks res (records.mono fun _ h => .inl (.inl h)) pool
      (Int.le_of_lt sign)
  · have step := old.advance (last := b) element.src file mode pos blocks orig.tree slots tables
      (fun fit bytes => vectorElement (pre := pre) (post := post) (base := (view d).regs[2])
        (len := (view d).regs[1]) table.count table.small
        table.copied full total fit bytes) res (nonnegativeCount (Bool.eq_false_iff.mpr sign)) records pool slotStep tableStep
    have index := Nat.lt_of_lt_of_le element.lt copy.small
    have fit := Nat.le_trans step.1 (Nat.min_le_right _ 4096)
    rw [ite_eq_right sign,addCount bound index fit]
    exact step.2.1

open Kernel.Proofs Kernel.Spec.Statement Kernel.Spec.Execution

private theorem vectorAt {sig : SignalSchedule} {j t : Nat}
    (reports : FileApplied (Payload (fun _ _ => WriteLeaf.Splice)))
    (blocks : WriteLeaf.BlockAtCall w e sig b)
    (boot : Booted pin w e b) (cov : CoveredPrefix e sig b t)
    (num : nr (traceWith e sig b) j = 3) (call : Call pin (traceWith e sig b) p j)
    (app : Files.Applied (traceWith e sig b) j t)
    (file : Files.File (traceWith e sig b j) p (traceWith e sig b j).cpu.GPR[7].toNat o u)
    (positive : 0 < (traceWith e sig b t).cpu.GPR[0].toInt) :
    VectorPrefix (traceWith e sig b j) p o u (traceWith e sig b t).cpu.GPR[0].toNat
      (Files.contents (traceWith e sig b t).cpu.external u) := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay boot
  have before := sim.state (cov.mono (Nat.le_of_lt app.order))
  have endAt := sim.state cov
  have initial := blocks boot (cov.mono app.order) call
  obtain ⟨ent,n,ip,issued⟩ := ProcessBoundary.issued boot (cov.mono app.order) call
  let s := Checked.Execution.traceWith e sig b
  have applied : Files.Applied s j t := by
    refine ⟨app.order,?_,?_,?_⟩
    · intro l lo hi
      have priv := app.kernel l lo hi
      rw [sim.state (cov.mono hi)] at priv
      exact priv
    · exact (congrArg (fun z : PlatformState => z.cpu.RIP) endAt.symm).trans app.pc
    intro l lo hi
    have seen := app.first l lo hi
    rw [sim.state (cov.mono (Nat.le_of_lt hi))] at seen
    exact seen
  have number : (regRax (s j).cpu).toNat = 3 := by
    dsimp only [s]
    rw [← before]
    exact num
  rw [before] at initial file
  rw [endAt] at positive
  rw [before,endAt]
  obtain ⟨_,k,h,arr,log⟩ := reports ent issued number file applied
  have route : ProcessPipeCall.DispatchRoute w e sig b j p ip k h := by
    obtain ⟨l,d,pre,src,hist,rd,kc,kept,data,_,v,y,fresh,hd,mt⟩ := arr
    refine ⟨l,d,pre,src,hist,rd,kc,kept,data,v,y,fresh,?_,mt⟩
    change SlotModel.SysTransition.Handler y (regRax (s j).cpu).toNat 0x200cae v
    rw [number]
    exact hd
  have orig : Original p (s j) h :=
    ⟨arr.scalar.buf,arr.scalar.len,ent.src.user.cpu.ready.slot.focus.tree,route.reads ent issued p⟩
  have front : Frame c6iMetalLayout.ramfsPool.contains
      (s j).cpu.external (s (j+1)).cpu.external :=
    ent.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp)))
  exact prefixOfVectorLog boot.1 orig file ent.src.resources.tables.boot.fs initial
    arr.records (front.trans arr.pool) log positive

theorem vectorPayload (bridge : FileBridge) (plans : PayloadPlans)
    (splice : WriteLeaf.SpliceBody)
    (blocks : ∀ w e sig b, WriteLeaf.BlockAtCall w e sig b) : VectorPayload := by
  have supplied : Supplies (fun _ _ => WriteLeaf.Splice) := by
    intro w i o x hw src
    exact splice hw (i ≠ 0) src o
  have reports : FileApplied (Payload (fun _ _ => WriteLeaf.Splice)) := bridge (plans supplied)
  intro r j t p o u cov num call app file positive
  have boot : Booted pin r.world r.env r.initial := by
    rw [pin_eq_pinned]
    exact r.boot
  exact vectorAt reports (blocks _ _ _ _) boot cov num call app file positive

end Harness.Proofs.ProcessToolFiles
