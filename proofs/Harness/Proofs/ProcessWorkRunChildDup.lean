import Harness.Proofs.ProcessWorkRunChildSlots
import Kernel.Proofs.ChildCreateDup
import Kernel.Proofs.SysCallDup2Balance

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace Harness.Proofs.ProcessWorkRun.Child
open X86 X86.Machine X86Proofs X86Proofs.Refine
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Spec.Layout
open Kernel.Proofs.Direct
open Kernel.Proofs.KernelObjects.FdPipe (FdTables)
open SlotModel.FsRun.Dup2
open ChildCreate (Binding Cell table_number table_cell)
open FsRun (TableBytes)
open ProcessView (link Next Call User)
open JobChannel.HTTPS.Agent Harness.Spec.Runtime

variable {q row : Fin 16} {f dst : Fin 32} {x z : View} {r : KernelRun}
    {j t h m : Nat} {d : BitVec 64}

private theorem emptyIndices {tables : FdTables x.ram} {words : Nat}
    (caller : SlotModel.FsRun.Fcntl.Caller x q 0x200cae)
    (post : Dup2Post x q 0x200cae words tables z)
    (src : x.regs[6] = 3) (dest : dst.val = x.regs[2].toNat)
    (writer : Cell x.ram q 3 row true) (empty : FsRun.number x.ram q dst = 0)
    (f : Fin 32) :
    FsRun.number z.ram q f = FsRun.number x.ram q (if f = dst then 3 else f) := by
  have sm : x.regs[6].toNat < 32 := by rw [src]; decide
  have small : x.regs[2].toNat < 32 := by rw [← dest]; exact dst.isLt
  have old : SlotModel.FsRun.Fcntl.index x.regs[6] sm = (3 : Fin 32) := by
    apply Fin.ext
    change x.regs[6].toNat = 3
    rw [src] <;> rfl
  have new : SlotModel.FsRun.Fcntl.index x.regs[2] small = dst := Fin.ext dest.symm
  have present : SlotModel.FsRun.Fcntl.Valid (SlotModel.FsRun.Fcntl.file x.ram q x.regs[6]) := by
    refine ⟨?_,file_bound tables q sm⟩
    change 0 < (SlotModel.FsRun.Fcntl.file x.ram q x.regs[6]).toNat
    rw [← slot_u16 x.ram q sm]
    change 0 < FsRun.number x.ram q (SlotModel.FsRun.Fcntl.index x.regs[6] sm)
    rw [old]
    exact Nat.pos_of_ne_zero writer.nonzero
  have vacant : SlotModel.FsRun.Fcntl.file x.ram q x.regs[2] = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [← slot_u16 x.ram q small]
    change FsRun.number x.ram q (SlotModel.FsRun.Fcntl.index x.regs[2] small) = 0
    rw [new,empty]
  rcases post with ⟨early,_⟩ | ⟨y,body,_,_,_,_,_,_,ram⟩ | ⟨_,occupied,_⟩
  · rcases early with bad | big | eq
    · exfalso
      apply bad
      rw [SlotModel.FsRun.Fcntl.lookupResult,ite_eq_right (show ¬ 31 < x.regs[6].toNat by omega),
        SlotModel.FsRun.Fcntl.status,ite_eq_left present]
    · omega
    · exfalso
      apply Nat.lt_irrefl 0
      have positive := present.1
      rw [eq,vacant] at positive
      exact positive
  · have valid : SlotModel.FsRun.Fcntl.Valid (SlotModel.FsRun.Fcntl.file y.ram q y.regs[6]) := by
      rw [file_body body]
      exact present
    rw [ram,emptyRam]
    by_cases matchDst : f = dst
    · rw [ite_eq_left matchDst,matchDst,← new,← old]
      exact congrArg UInt16.toNat (put_alias (p := q) _ body sm small).number
    have apart : (q,f) ≠ (q,⟨x.regs[2].toNat,small⟩) :=
      fun eq => matchDst ((Prod.mk.inj eq).2.trans new)
    rw [ite_eq_right matchDst,FsRun.number,FsRun.number,(put_other small _ _ _ q f apart).1,
      counted_slots valid,← frame_slots body caller q f]
  exact (occupied vacant).elim

private def Copied (a b : PlatformState) (q : Fin 16) (dst : Fin 32) : Prop :=
  ∀ f : Fin 32,
    let fromFd := if f = dst then (3 : Fin 32) else f
    FsRun.number b.cpu.external q f = FsRun.number a.cpu.external q fromFd ∧
    ∀ row, Cell a.cpu.external q fromFd row true → Cell b.cpu.external q f row true

private theorem checkedCopy {w : InitialWorld} {e : PlatformEnv} {sig : Kernel.Spec.Execution.SignalSchedule}
    {b c : PlatformState} {ip : Addr}
    (ans : ProcessFiles.DupAt w e sig b j q ip t c)
    (src : (Kernel.Proofs.Checked.Execution.traceWith e sig b j).cpu.GPR[7] = 3)
    (dest : dst.val = (Kernel.Proofs.Checked.Execution.traceWith e sig b j).cpu.GPR[6].toNat)
    (writer : Binding (Kernel.Proofs.Checked.Execution.traceWith e sig b j) q 3 row true)
    (empty : FsRun.number (Kernel.Proofs.Checked.Execution.traceWith e sig b j).cpu.external q dst = 0) :
    Copied (Kernel.Proofs.Checked.Execution.traceWith e sig b j) c q dst := by
  obtain ⟨_,_,_,entry,_,a,_,_,_,_,_,fresh,hd,mt,_,_,_,_,_,_,_,v,post,ex,_,vm⟩ := ans
  have caller : SlotModel.FsRun.Fcntl.Caller (view a) q 0x200cae :=
    (SlotModel.FsRun.Desc.dup2Caller fresh.toCaller
      (by rw [fresh.spAt]; unfold SlotModel.FsRun.Fcntl.Stack; decide) hd).actual mt
  have begin := ProcessFiles.DupAt.enter entry fresh hd mt
  have last : Frame TableBytes v.ram c.cpu.external :=
    vm.mem.mono fun _ hp => FsRun.Records.input (TableBytes.records hp)
  have source : (view a).regs[6] = 3 := by
    rw [mt.regs]
    exact (hd.args 0).2.1.trans ((fresh.user _ entry.origin.regs).2.1.trans src)
  have target : dst.val = (view a).regs[2].toNat := by
    rw [mt.regs]
    exact dest.trans (congrArg BitVec.toNat
      ((hd.args 0).2.2.1.trans (fresh.user _ entry.origin.regs).2.2.1)).symm
  have held : Cell (view a).ram q 3 row true :=
    (table_cell begin).mpr (ChildCreate.Binding.slot (f := 3) writer)
  have vacant := (table_number begin q dst).trans empty
  have sv : SlotModel.FsRecovery.Close.Survivors (view a).ram v.ram := by
    rcases ex.chan with kept | ⟨_,_,kept,_⟩ <;> exact kept.files
  intro f
  have idx := emptyIndices caller post source target held vacant f
  refine ⟨(table_number last q f).trans (idx.trans (table_number begin q _)),?_⟩
  intro pipe prev
  obtain ⟨o,num,kind,obj⟩ := (table_cell begin).mpr prev
  have same := idx.trans num
  obtain ⟨tag,which⟩ := ProcessFiles.surviving_fields (o := o) sv
    (ex.runtime.balanced.holds q f o same)
  exact (table_cell last).mpr ⟨o,same,by rw [tag]; exact kind,by rw [which]; exact obj⟩

private theorem Dup.copy (dup : Dup r q j d) (cov : r.Covered t)
    (app : ProcessView.Files.Applied r.state j t) (dest : dst.val = d.toNat)
    (writer : Binding (r.state j) q 3 row true)
    (empty : FsRun.number (r.state j).cpu.external q dst = 0) :
    Copied (r.state j) (r.state t) q dst := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have call : Call pin r.state q j := by rw [pin_eq_pinned]; exact dup.call
  have sim : Kernel.Proofs.Refinement.Match r.env r.signals r.initial := ProcessBoundary.replay boot
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued boot (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  unfold Harness.Spec.Runtime.Run.state at seen
  rw [sim.state cov] at seen
  obtain ⟨u,le,pub,ans⟩ := ProcessFiles.dupResult ent issued
    (by rw [← pre]; exact congrArg BitVec.toNat dup.number) app.order (.inr seen)
  have eq := ProcessFiles.unique (ProcessFiles.physicalApplied sim (cov.mono le) pub) app
  subst u
  have target := dest.trans (congrArg BitVec.toNat dup.dest).symm
  have src := dup.fd
  unfold Harness.Spec.Runtime.Run.state at src target writer empty ⊢
  rw [pre] at src target writer empty
  rw [pre,sim.state cov]
  exact checkedCopy ans src target writer empty

theorem Duplicated.slots (dup : Duplicated r q j h d)
    (frame : ChildCreate.ApproachFrame) (stable : BlockFrame.AtUser)
    (cov : r.Covered h) (stop : User r.state h q)
    (live : ∀ u, j ≤ u → u ≤ h → Transport.live link (r.state u) q)
    (dest : dst.val = d.toNat) (writer : Binding (r.state j) q 3 row true)
    (empty : FsRun.number (r.state j).cpu.external q dst = 0) (f : Fin 32) :
    FsRun.number (r.state h).cpu.external q f =
      FsRun.number (r.state j).cpu.external q (if f = dst then 3 else f) ∧
    (Binding (r.state j) q (if f = dst then 3 else f).val row true →
      Binding (r.state h) q f.val row true) := by
  obtain ⟨call,l,next,_,gap⟩ := dup
  obtain ⟨t,lt,app,rest⟩ := call.after frame stable cov stop live next gap
  have state := call.copy (cov.mono (Nat.le_trans (Nat.le_of_lt lt) gap.le)) app
    dest writer empty f
  refine ⟨(rest.index f).trans state.1,?_⟩
  intro old
  have atT := state.2 row (ChildCreate.Binding.slot (f := if f = dst then 3 else f) old)
  obtain ⟨o,idx,kind,obj⟩ := atT
  obtain ⟨tag,which⟩ := rest.fields f o idx
  unfold FsRun.fileKind at tag
  unfold FsRun.object at which
  rw [Nat.add_sub_cancel] at tag which
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  exact Cell.binding (f := f) (ChildBirth.atUser boot cov stop.1).2
    ⟨o,(rest.index f).trans idx,tag.trans kind,which.trans obj⟩

end Harness.Proofs.ProcessWorkRun.Child
