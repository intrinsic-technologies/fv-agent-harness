import Kernel.Proofs.UserCopyCallerSite
import Kernel.Proofs.UserCopyCallerIO

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {a : PlatformState} {ret s : Addr} {j : Nat} {i : Fin 16} {k : Nat}

variable [Kernel.Proofs.NetworkConfig]

theorem _root_.Kernel.Proofs.Direct.CopyGuard.readTrapPlanXKS (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e a)
    (seg : Trap.Segments a) (Ci : C → i ≠ 0)
    (h : SysRead.Caller s ret (view a)) (st : SysRead.Stack s)
    (ctx : SysRead.Resident a.cpu.external i) (fs : SysRead.Files w a.cpu.external)
    (arg : (view a).regs[7] = Transport.proc KernelLinkMap.pinned i) (hret : ret ≠ 0x202520)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (CopyGuard.WithSite e sig i (CodeCheck (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig
        (WithRx (WithRows (TameKcS C (NonRow PhysKeep) (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig) w e sig j a)))) n j a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a (SysRead.Post i s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) :=
  guardedReadTrapPlanXKS (CopyGuard.Caller.trap (Trap.handler he))
    he ready seg Ci h st ctx fs arg hret kc

theorem _root_.Kernel.Proofs.Direct.CopyGuard.readTrapPlanXKS0 (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e a)
    (seg : Trap.Segments a) (Ci : C → i ≠ 0)
    (h : SysRead.Caller s ret (view a)) (st : SysRead.Stack s)
    (ctx : SysRead.Resident a.cpu.external i) (fs : SysRead.Files w a.cpu.external)
    (arg : (view a).regs[7] = Transport.proc KernelLinkMap.pinned i) (hret : ret ≠ 0x202520)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (CopyGuard.WithSite e sig i (CodeCheck (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig
        (WithRx (WithRows (TameKcS C (NonRow PhysKeep0) (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig) w e sig j a)))) n j a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a (SysRead.Post i s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) :=
  guardedReadTrapPlanXKS0 (CopyGuard.Caller.trap (Trap.handler he))
    he ready seg Ci h st ctx fs arg hret kc

end

end Kernel.Proofs.Direct.SlotModel.SysTransition
