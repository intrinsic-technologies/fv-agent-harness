import Kernel.Proofs.FamilyVectorIOWriteFilter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false

theorem writevTrapPlanF0 {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {i : Fin 16} {t ret : Addr} {j : Nat} {a : PlatformState}
    (he : EnvValid c6iMetalLayout e) (h : Caller t ret (view a))
    (env : Env i t (view a)) (deep : 0x1220070 ≤ t.toNat) (Ci : C → i ≠ 0)
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (fs : Direct.FsRun.RuntimeTables w a.cpu.external) (io : DwordCompare.Write.Resources a.cpu.external)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (SegCheckS0 w e sig C (HighCopy.PoolLog w) j a) n j a
      (fun _ c => HighCert.TrapResult NoDev w e a (WritevDoneF w t ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) :=
  RxLocalF.Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocalS0.Kernel.Proofs.Direct.SlotModel.VectorIO.RxLocal0.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.VectorIO.Writev.writevTrapPlanW
    he h env deep Ci writeFileCallsPhys ready seg fs io kc

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
