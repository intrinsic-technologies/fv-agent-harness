import Kernel.Proofs.FamilyVectorsPollServiceRetry

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.StackCopy
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp stateWord)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtRetryHandler procWord saved ParkKeep PollServiceKeep
  pollServiceKeep_kfree pollServiceKeep_klow)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.Schedule (procAddr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x a c : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool} {first n k j l : Nat}
  {t : Addr} {i : Fin 16} {xm z y : View} {r : Addr} {m0 : Ram}

abbrev ScanExact (i : Fin 16) (t ret : Addr) (xm z : View) : Prop :=
  (∃ r, z.pc = 0x20886a ∧ Scanned i t ret r xm z) ∨ ReadFault t ret xm z

abbrev WaitExact (i : Fin 16) (t ret : Addr) (xm z : View) : Prop :=
  (∃ r y0, Waited i t ret r xm y0 z) ∨ ReadFault t ret xm z

theorem servicePollScanExact [Kernel.Proofs.NetworkConfig] (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (st : Stack t) (small : (count xm).toNat ≤ 32) (on : canNet xm.ram ≠ 0)
    (tables : KernelObjects.FdPipe.FdTables m0) (bal : FsRun.Balanced m0) (ends : FsRun.Ends m0)
    (fr0 : Frame (LowKeep 0) m0 xm.ram) :
    ∀ r i l c, (count xm).toNat - i = r → i ≤ (count xm).toNat → Stage w e a (LoopAt t ret xm i) l c →
      ∃ n, Resume.PlanCost e sig (SysTransition.PollTickXZ w e sig base (pollJ 0)) n l c
        (Stage w e a (ScanExact 0 t ret xm)) := by
  intro r
  induction r with
  | zero =>
    intro i l c hr hle stg
    have hi : i = (count xm).toNat := by omega
    rw [hi] at stg
    exact ⟨0,.here (Stage.mono stg fun z ⟨y0,s,_,lp⟩ =>
      Or.inl ⟨_,(LoopN.finish s st lp).1,(LoopN.finish s st lp).2⟩)⟩
  | succ r ih =>
    intro i l c hr hle stg
    have hj : i < (count xm).toNat := by omega
    obtain ⟨n1,p1⟩ := entryPlanXZ base he hw st small on tables bal ends fr0 hj stg
    obtain ⟨n2,p2⟩ := RunGuardCold.Cost.bindVariable (S := Stage w e a (ScanExact 0 t ret xm)) p1
      fun st1 => ih (i+1) _ _ (by omega) (by omega) st1
    exact ⟨_,p2⟩

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
