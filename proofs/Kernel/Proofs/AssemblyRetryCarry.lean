import Kernel.Proofs.AssemblyRetryLocal
import Kernel.Proofs.FamilyVectorIOParkServiceAccessTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (VisitInvariant WaitSlotAt ServiceParent)
open Kernel.Proofs.Direct.RunGuardCold (ParkHandler ParkReturn ReapStable ReapMemory)
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (fdBytes same_entry)
open Kernel.Proofs.Direct.ProcessRun (field_load RoleStep)
open Kernel.Proofs.Direct.FamilyWait4 (Stack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem waitParentStep {w e sig b i k x y o} (hw : valid w)
    (hit : WaitParkTickS w e sig b i k x y o) (prior : ServiceParent x.cpu.external) :
    ServiceParent y.cpu.external := by
  have chk := CodeCheck.dropWait hit.1
  rcases chk.1.2.1 with tame | ⟨v,f⟩
  · exact prior.frame (CodeCheck.roles hw ⟨⟨chk.1.1,⟨tame.1,chk.1.2.2⟩⟩,chk.2⟩)
  rcases f.2.1 with ⟨_,clear⟩ | ⟨old,parent⟩
  · apply prior.store clear (by decide)
    intro used
    exact (used ((field_load y v (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec (RoleStep.release clear).2))).elim
  · apply prior.store parent (by decide)
    intro used
    have same : Kill.stateWord y.cpu.external v = Kill.stateWord x.cpu.external v :=
      Kill.fieldEq (parent.apart (by decide) (by decide) (by decide) (.inr (.inr (by decide))))
        (by decide)
    exact (used (same.trans old)).elim

theorem waitReapMemory {w e sig b u ret idle flag j a m l y}
    (out : ParkReturn w e sig b u ret idle flag 24 j a m l y)
    (fr : Frame (Kept0 (retrySp idle) a.cpu.external) a.cpu.external y.cpu.external) :
    ReapMemory a.cpu.external y.cpu.external := by
  have stack : Stack (retrySp idle) := .inr (retrySp.choice idle)
  have fds (i : Fin 16) : Frame (fdBytes i) a.cpu.external y.cpu.external := by
    apply fr.mono
    intro p hp
    unfold fdBytes Window at hp
    have := i.isLt
    exact kept0_intro stack (.inl (by omega)) fun k hk => by have := k.isLt; omega
  constructor
  · apply fr.mono
    intro p hp
    unfold Window at hp
    exact kept0_intro stack (.inl (by omega)) fun k hk => by have := k.isLt; omega
  · intro before i dead d
    rw [← FsRecovery.entry_number,same_entry (fds i) d,FsRecovery.entry_number]
    apply before i
    rcases out.state i with same | ⟨_,zombie,_⟩
    · change Schedule.stateWord y.cpu.external i = 0 ∨ Schedule.stateWord y.cpu.external i = 3 at dead
      rw [same] at dead
      exact dead
    · exact .inr zombie

end Kernel.Proofs.Direct.SlotModel.SysTransition
