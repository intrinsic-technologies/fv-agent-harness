import Kernel.Proofs.ProcessFilesWriteLeafWords
import Kernel.Proofs.ProcessFilesWriteLeafSpliceProof
import Kernel.Proofs.ProcessFilesWriteLeafInput
import Kernel.Proofs.ProcessFilesWriteLeafValue
import Kernel.Proofs.ProcessFilesWriteLeafTables
import Kernel.Proofs.ProcessFileBlocksFrame
import Kernel.Proofs.ProcessFilesPhysical

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open ProcessView.Files (Applied File Inode Description generation contents size byte Delta)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.ProcessRun.ExecPre (pool_stable)
open SlotModel.RamfsWrite (PoolFrame)
open SlotModel.DwordCompare.Write (LowReturn Written FileDone FileEntry fileIndex filePos
  channelsTrans outsideOffset count countBound spill)
open SlotModel.SysSeek (rowRead)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c h x : PlatformState} {i : Fin 16} {j t n l : Nat} {ip v : Addr}
  {o : Description} {u : Inode} {y z d : View}

private theorem deltaOf (held : File x i x.cpu.GPR[7].toNat o u) (nr : x.cpu.GPR[0].toNat = 1)
    (same : ∀ a, generation c.cpu.external a = generation x.cpu.external a)
    (only : ∀ a, contents c.cpu.external a ≠ contents x.cpu.external a →
      a = u ∧ 0 < c.cpu.GPR[0].toInt) :
    Delta x c i := by
  intro a _
  refine ⟨fun ne => (ne (same a)).elim,fun _ diff => ?_⟩
  obtain ⟨eq,pos⟩ := only a diff
  subst a
  refine ⟨by omega,o,.inl ⟨BitVec.eq_of_toNat_eq nr,held,?_⟩⟩
  rw [BitVec.toInt_eq_toNat_cond] at pos
  split at pos <;> omega

variable [Kernel.Proofs.NetworkConfig]

private theorem checkedFile (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (arr : Arrived w e sig b j i ip 1 l h)
    (out : Written w (view h) i 0x123feb0 0x200cae o v d)
    (entry : FileEntry (view h) i 0x123feb0 0x200cae o y)
    (exit : SlotModel.ColdGuardWrite.Exit w y (0x123feb0-64) (fileIndex (view h) o) v z)
    (report : Splice (view h) o v y z)
    (done : FileDone (view h) 0x123feb0 0x200cae o v z.ram d)
    (mt : Direct.HighCert.Matches (fun _ => False) d (view c))
    (post : PoolFrame d.ram c.cpu.external)
    (pre : PoolFrame (Checked.Execution.traceWith e sig b j).cpu.external h.cpu.external) :
    let a := Checked.Execution.traceWith e sig b j
    File a i a.cpu.GPR[7].toNat o u → a.cpu.GPR[0].toNat = 1 → Blocks a.cpu.external →
    (ofKind a.cpu.external o.val = 1 →
      ProcessView.Files.mode a.cpu.external u &&& 0o170000 = 0o100000 ∧
      ProcessView.Files.offset a.cpu.external o < 2^63) →
    Delta a c i ∧ (0 ≤ c.cpu.GPR[0].toInt →
      ProcessView.Files.Write a c i a.cpu.GPR[7].toNat a.cpu.GPR[6].toNat
        a.cpu.GPR[2].toNat c.cpu.GPR[0].toNat) := by
  dsimp only
  let a := Checked.Execution.traceWith e sig b j
  intro held nr blocks regular
  have src := (entrySource ent call arr).1
  have fs := ent.src.resources.tables.boot.fs
  have header : Frame FsRun.Metadata a.cpu.external h.cpu.external :=
    arr.scalar.tables.mono fun _ hp => .inl hp
  have checked : CheckedBlocks a.cpu.external := ⟨blocks,fs.blk⟩
  have first := rowMeta arr.records
  have last : Frame FsRun.TableBytes d.ram c.cpu.external :=
    mt.direct.mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)
  have after := metaTable last
  have full : Frame FsRun.TableBytes z.ram c.cpu.external :=
    (done.frame.mono (fun _ hp => outsideOffset.tables o hp)).trans last
  have keep : PoolFrame z.ram c.cpu.external :=
    (done.frame.mono fun _ hp => poolOffset o hp).trans post
  have same (a' : Inode) :
      generation c.cpu.external a' = generation a.cpu.external a' := by
    rw [generation_read,generation_read,← after.id a'.isLt]
    exact (writtenId src out a').trans (first.id a'.isLt).symm
  have result : c.cpu.GPR[0] = v := (congrArg (·[0]) mt.regs).trans out.out.ax
  have index : fileIndex (view h) o = u.val :=
    object_at (file_frame (y := h) arr.scalar.tables held)
  have bytes (a' : Inode) :
      contents c.cpu.external a' =
        if a'.val = u.val ∧ 0 < v.toInt then
          (contents a.cpu.external a').take (base a.cpu.external o u) ++
            List.replicate (base a.cpu.external o u - size a.cpu.external a') (0 : UInt8) ++
            payload y.ram v.toNat ++
            (contents a.cpu.external a').drop (base a.cpu.external o u + v.toNat)
        else contents a.cpu.external a' := by
    have data := report.2.2 (checked.frame header).toBlocks a'
    have pos : (filePos (view h).ram o).toNat = base a.cpu.external o u := baseAt arr.records held
    have before : contents (view h).ram a' = contents a.cpu.external a' :=
      contents_frame fs first pre a'
    have len : size (view h).ram a' = size a.cpu.external a' := by
      rw [size_read,size_read]
      exact congrArg BitVec.toNat (first.size a'.isLt).symm
    rw [contents_frame exit.state.boot.fs (metaTable full) keep a']
    simpa only [index,pos,before,len] using data
  refine ⟨deltaOf held nr same ?_,?_⟩
  · intro a' diff
    have hit : a'.val = u.val ∧ 0 < v.toInt := by
      apply Classical.byContradiction
      intro miss
      exact diff ((bytes a').trans (ite_eq_right miss))
    exact ⟨Fin.ext hit.1,by rw [result]; exact hit.2⟩
  intro ok
  rw [result] at ok ⊢
  obtain ⟨bound,empty⟩ := report.2.1 ok
  have regularKind : ofKind a.cpu.external o.val = 1 :=
    (rowRead arr.records o 4 32 (by decide)).symm.trans out.reg.tag
  obtain ⟨mode,low⟩ := regular regularKind
  have channels := channelsTrans (FsRun.TableBytes.channels arr.scalar.tables)
    (channelsTrans out.channels (FsRun.TableBytes.channels last))
  have lim := Nat.le_trans bound (countBound _)
  refine ⟨o,u,held,fileChannels channels held,mode,accessAt arr.records out.reg.allow,?_,?_,
    offsetAt arr.records held fs low out mt ok lim,?_⟩
  · rw [← arr.scalar.len]
    exact bound
  · intro zero
    exact congrArg BitVec.toNat (arr.scalar.len.symm.trans (empty (BitVec.eq_of_toNat_eq zero)))
  intro pos
  have signed : 0 < v.toInt := by
    rw [BitVec.toInt_eq_toNat_cond] at ok ⊢
    split <;> omega
  exact ⟨payload y.ram v.toNat,by simp [payload],payloadAt ent call arr entry bound,
    (bytes u).trans (ite_eq_left ⟨rfl,signed⟩)⟩

private theorem checkedEffect (ans : SelectedAt w e sig b j i ip o Splice t c)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) :
    let a := Checked.Execution.traceWith e sig b j
    File a i a.cpu.GPR[7].toNat o u → a.cpu.GPR[0].toNat = 1 → Blocks a.cpu.external →
    (ofKind a.cpu.external o.val = 1 →
      ProcessView.Files.mode a.cpu.external u &&& 0o170000 = 0o100000 ∧
      ProcessView.Files.offset a.cpu.external o < 2^63) →
    Delta a c i ∧ (0 ≤ c.cpu.GPR[0].toInt →
      ProcessView.Files.Write a c i a.cpu.GPR[7].toNat a.cpu.GPR[6].toNat
        a.cpu.GPR[2].toNat c.cpu.GPR[0].toNat) := by
  dsimp only
  let a := Checked.Execution.traceWith e sig b j
  intro held nr blocks regular
  obtain ⟨_,_,_,h,arr,_,_,_,_,_,_,_,d,result,mt,stable⟩ := ans
  have initial : PoolFrame a.cpu.external (Checked.Execution.traceWith e sig b (j+1)).cpu.external :=
    ent.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp)))
  have pre := initial.trans arr.pool
  have hw := ent.here.boot.1
  have post : PoolFrame d.ram c.cpu.external := stable.mono fun _ hp => pool_stable hw hp
  have reject (low : LowReturn (view h) i 0x123feb0 0x200cae d)
      (neg : d.regs[0].toInt < 0) (pool : PoolFrame h.cpu.external d.ram) :
      Delta a c i ∧ c.cpu.GPR[0].toInt < 0 := by
    have src := (entrySource ent call arr).1
    have metadata : Frame FsRun.Metadata a.cpu.external c.cpu.external :=
      (arr.scalar.tables.mono fun _ hp => .inl hp).trans
        ((lowMetadata src.area low).trans
          (mt.direct.mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records (.inl hp))))
    have ret : c.cpu.GPR[0] = d.regs[0] := congrArg (·[0]) mt.regs
    exact ⟨delta_frame ent.src.resources.tables.boot.fs
      (MetaAgree.of_agreeOn (FsRun.metadata_agreement metadata) (by simp [ramfsInvSupport]))
      (pre.trans (pool.trans post)),by rw [ret]; exact neg⟩
  cases result with
  | denied q =>
    have fail := reject (.stop _ (.inl rfl) q) (by rw [q.ax]; decide)
      (q.frame.mono fun p hp => by
        have lo : 0x100000000 ≤ p.toNat := hp.1
        unfold Window
        simp only [BitVec.reduceAdd,BitVec.reduceToNat]
        omega)
    exact ⟨fail.1,fun ok => (Int.not_lt_of_ge ok fail.2).elim⟩
  | fault bad q =>
    have fail := reject (.fail bad q) (by rw [q.out.ax]; decide)
      (q.frame.mono fun _ hp => (poolBuffer (entrySource ent call arr).1.area (view h) hp).1)
    exact ⟨fail.1,fun ok => (Int.not_lt_of_ge ok fail.2).elim⟩
  | file out _ entry exit report done =>
    exact checkedFile ent call arr out entry exit report done mt post pre held nr blocks regular

theorem effect (files : FileAtCall w e sig b) (blocks : BlockAtCall w e sig b) :
    EffectFor w e sig b 1 := by
  intro i j t hb cov call nr num app
  obtain ⟨o,u,held⟩ := descriptor num nr
  have fs := (files hb (cov.mono app.order) call held).1
  have bl := blocks hb (cov.mono app.order) call
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen
  rw [pre] at held fs bl
  have number : (Checked.Execution.traceWith e sig b j).cpu.GPR[0].toNat = 1 := by
    rw [← pre]
    exact nr
  have reports : Reports w i o Splice := fun hw src => spliceBody hw (i ≠ 0) src o
  obtain ⟨m,le,applied,ans⟩ := resultAt ent issued held number reports app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  obtain ⟨delta,success⟩ := checkedEffect ans ent issued held number bl fs
  rw [← pre,← sim.state cov] at delta
  refine ⟨delta,?_,?_⟩
  · by_cases bad : (traceWith e sig b t).cpu.GPR[0].toInt < 0
    · exact .inl bad
    right
    simp only [ProcessView.Files.Success,nr]
    rw [sim.state cov] at bad
    rw [pre,sim.state cov]
    exact success (by omega)
  · intro mkdir
    exact absurd (nr.symm.trans mkdir) (by decide)

theorem contract (files : FileAtCall w e sig b) (blocks : BlockAtCall w e sig b) :
    Contract w e sig b := ⟨effect files blocks,words⟩

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
