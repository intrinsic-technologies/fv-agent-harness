import Kernel.Proofs.ProcessFilesPhysical
import Kernel.Proofs.ProcessFilesReadSuccess
import Kernel.Proofs.ProcessFilesReadReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open ProcessView.Files (Applied File Inode Description)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t n : Nat} {ip : Addr}
  {o : Description} {u : Inode}

theorem SelectedAt.read (ans : SelectedAt w e sig b j i ip o t c) :
    ReadAt w e sig b j i ip t c := by
  obtain ⟨rp,long,l,h,arr,secure,rd,sg,k,d,checked,bk,z,result,mt,fr⟩ := ans
  exact ⟨rp,long,l,h,arr,secure,rd,sg,k,d,checked,bk,z,result.1,mt,fr⟩

theorem SelectedAt.value (ans : SelectedAt w e sig b j i ip o t c)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i) (call : IssuedCall w e sig b j i n ip)
    (held : File (Checked.Execution.traceWith e sig b j) i (Checked.Execution.traceWith e sig b j).cpu.GPR[7].toNat o u)
    (regular : ofKind (Checked.Execution.traceWith e sig b j).cpu.external o.val = 1 →
      ProcessView.Files.mode (Checked.Execution.traceWith e sig b j).cpu.external u &&& 0o170000 = 0o100000)
    (ok : 0 ≤ c.cpu.GPR[0].toInt) :
    ProcessView.Files.Read (Checked.Execution.traceWith e sig b j) c i (Checked.Execution.traceWith e sig b j).cpu.GPR[7].toNat
      (Checked.Execution.traceWith e sig b j).cpu.GPR[6].toNat (Checked.Execution.traceWith e sig b j).cpu.GPR[2].toNat c.cpu.GPR[0].toNat := by
  obtain ⟨_,_,_,h,arr,_,_,_,_,_,_,_,z,result,mt,_⟩ := ans
  have initial : Frame c6iMetalLayout.ramfsPool.contains
      (Checked.Execution.traceWith e sig b j).cpu.external (Checked.Execution.traceWith e sig b (j+1)).cpu.external :=
    ent.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp)))
  refine readSuccess (x := Checked.Execution.traceWith e sig b j) (h := h) (d := c) (i := i) (o := o) (u := u) (z := z) arr.scalar arr.records (initial.trans arr.pool) held
    ent.src.resources.tables.boot.fs regular ?_ result mt ok
  obtain ⟨_,_,pre,src,hist,rd,kc,_,_,_,_,_,fresh,hd,rel⟩ := arr
  obtain ⟨_,_,_,_,res,_⟩ :=
    RunGuardCold.Fresh.readEntry call ent.src pre src hist rd kc fresh hd rel
  exact res.tree

theorem readApplied (hb : Booted pin w e b) (cov : CoveredPrefix e sig b t)
    (call : ProcessView.Call pin (traceWith e sig b) i j)
    (nr : (traceWith e sig b j).cpu.GPR[0].toNat = 0)
    (held : File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u)
    (regular : ofKind (traceWith e sig b j).cpu.external o.val = 1 →
      ProcessView.Files.mode (traceWith e sig b j).cpu.external u &&& 0o170000 = 0o100000)
    (app : Applied (traceWith e sig b) j t) :
    ProcessView.Files.Effect (traceWith e sig b) i j t := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen
  rw [pre] at held regular
  obtain ⟨m,le,applied,ans⟩ := fileReadResult ent issued held (by rw [← pre]; exact nr)
    app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  obtain ⟨metadata,pool⟩ := ans.read.preserved hb.1
    (ent.log.frame.mono fun _ hp => .inr (.inr (.inr (.inl hp))))
  have delta := delta_frame (i := i) ent.src.resources.tables.boot.fs
    (MetaAgree.of_agreeOn (FsRun.metadata_agreement metadata) (by simp [ramfsInvSupport])) pool
  rw [← pre,← sim.state cov] at delta
  refine ⟨delta,?_,?_⟩
  · by_cases bad : (traceWith e sig b t).cpu.GPR[0].toInt < 0
    · exact .inl bad
    right
    simp only [ProcessView.Files.Success,nr]
    rw [sim.state cov] at bad
    rw [pre,sim.state cov]
    exact ans.value ent issued held regular (by omega)
  · intro mkdir
    exact absurd (nr.symm.trans mkdir) (by decide)

end Kernel.Proofs.Direct.ProcessFiles
