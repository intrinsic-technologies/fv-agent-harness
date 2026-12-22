import Kernel.Proofs.NicAdminMacWriteServiceFrame
import Kernel.Proofs.FamilyVectorIOParkServiceAccessBase
import Kernel.Proofs.FamilyVectorIOWriteParkRxCheck

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false

theorem Writev.writeTrapPlanKX0 {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i : Fin 16} {s ret : Addr} {k : Nat} {C : Prop}
    (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (Ci : C → i ≠ 0) (src : DwordCompare.Write.Source w i s ret (view b))
    (_calls : SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.FileCallsTameP
      w C (view b) i s ret)
    (ready : HighCert.Ready w e b) (seg : Trap.Segments b)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (SegCheckX0 w e sig C (HighCopy.PoolLog w) k b) n k b
      (fun _ c => HighCert.TrapResult (fun _ => False) w e b
          (DwordCompare.Write.RawPost w (view b) i s ret) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,pos,plan⟩ := SysTransition.writeTrapPlanSK0 (C := C) (k := k) he hw Ci src ready seg kc
  exact ⟨n,pos,plan.map fun _ _ _ _ _ hit => SysTransition.ReadRowCheck.toX hit⟩

theorem Writev.writeTrapPlanKS0 {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i : Fin 16} {s ret : Addr} {k : Nat} {C : Prop}
    (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (Ci : C → i ≠ 0) (src : DwordCompare.Write.Source w i s ret (view b))
    (_calls : SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.FileCallsTameP
      w C (view b) i s ret)
    (ready : HighCert.Ready w e b) (seg : Trap.Segments b)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (SegCheckS0 w e sig C (HighCopy.PoolLog w) k b) n k b
      (fun _ c => HighCert.TrapResult (fun _ => False) w e b
          (DwordCompare.Write.RawPost w (view b) i s ret) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) :=
  SysTransition.writeTrapPlanSK0 (C := C) (k := k) he hw Ci src ready seg kc

end Kernel.Proofs.Direct.SlotModel.VectorIO

vecx0_read Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.writevParkTypedOf
vecxs0_read Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.writevParkTypedOf
