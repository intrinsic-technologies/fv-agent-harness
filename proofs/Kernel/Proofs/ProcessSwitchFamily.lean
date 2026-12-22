import Kernel.Proofs.ProcessSwitchTarget

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessRun (field field_load lm)
open SlotModel.Kill (stateWord pidWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 430000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {i v : Fin 16} {k : Nat} {pid : Addr}

theorem LiveTarget.atCut (boot : Booted pin w e b) (cov : CoveredPrefix e sig b k)
    (seen : ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3)
    (actual : traceWith e sig b k = x) (live : Transport.live lm x v)
    (parent : field x v 696 = field x i lm.procPidOff)
    (eq : (field x v lm.procPidOff).toNat = pid.toNat) :
    LiveTarget x.cpu.external i v pid := by
  have family := familyAt boot cov seen actual
  obtain ⟨d,lo,first⟩ := RunIngress.firstUserUpTo _ k seen
  have current := (ProcessBoundary.family.work.physical.controls boot first lo cov).2 seen
  have bound : (memLoad x.cpu.external 0x20d1f4 32).toNat ≤ 0x7fffffff := by
    rw [← actual]
    exact current.bound.2
  have occupied : stateWord x.cpu.external v ≠ 0 := by
    have st : stateWord x.cpu.external v = (field x v lm.procStateOff).toBitVec :=
      field_load x v (off := 688) (by decide)
    intro zero
    exact ProcessRun.free_not_live (UInt32.toBitVec_inj.mp (st.symm.trans zero)) live
  obtain ⟨_,pos,small⟩ := family.rows v occupied
  have which : (pidWord x.cpu.external v).toNat = pid.toNat :=
    (congrArg BitVec.toNat (field_load x v (off := 692) (by decide))).trans eq
  change (pidWord x.cpu.external v).toNat < (memLoad x.cpu.external 0x20d1f4 32).toNat at small
  exact LiveTarget.ofUnique (by omega) (by omega) live parent eq family.unique

end Kernel.Proofs.Direct.ProcessSwitch
