import Kernel.Proofs.ProcessRingsReadPlan
import Kernel.Proofs.SysTransitionReadParkTyped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {b x a c : PlatformState} {u : Option (Fin 16)} {ret s sp : Addr} {idle flag : Bool}
  {first n k j l : Nat} {i : Fin 16} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {Q : View → Prop} {m m' : Ram}

theorem PhysLocal.Kernel.Proofs.Direct.SlotModel.SysTransition.readTrapPlanK
    (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e a)
    (seg : Trap.Segments a) (Ci : C → i ≠ 0)
    (h : SysRead.Caller s ret (view a)) (st : SysRead.Stack s)
    (ctx : SysRead.Resident a.cpu.external i) (fs : SysRead.Files w a.cpu.external)
    (arg : (view a).regs[7] = Transport.proc KernelLinkMap.pinned i) (hret : ret ≠ 0x202520)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (CodeCheck (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig
        (WithRows (TameKcR C (NonRow PhysKeep) e sig) w e sig j a)) n j a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a (SysRead.Post i s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) :=
  readTrapPlanPhys he ready seg Ci h st ctx fs arg hret kc

end Kernel.Proofs.Direct.SlotModel.SysTransition
