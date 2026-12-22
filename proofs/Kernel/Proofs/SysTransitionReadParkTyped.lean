import Kernel.Proofs.ProcessRingsReadPlan
import Kernel.Proofs.ProcessRingsKeepPhys
import Kernel.Proofs.SysTransitionReadPhys
import Kernel.Proofs.SysTransitionReadParkReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (WithControl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {n k j : Nat} {a b c base : PlatformState} {i : Fin 16} {s ret : Addr} {o : StepObs} {p : Addr}
  {J : Addr → UInt8 → Prop} {R : Resume.Post} {u : Option (Fin 16)} {idle flag : Bool}
  {first : Nat} {x : PlatformState}

theorem readTrapPlanPhys (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e a)
    (seg : Trap.Segments a) (Ci : C → i ≠ 0)
    (h : SysRead.Caller s ret (view a)) (st : SysRead.Stack s)
    (ctx : SysRead.Resident a.cpu.external i) (fs : SysRead.Files w a.cpu.external)
    (arg : (view a).regs[7] = Transport.proc KernelLinkMap.pinned i) (hret : ret ≠ 0x202520)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (CodeCheck (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig
        (WithRows (TameKcR C (NonRow PhysKeep) e sig) w e sig j a)) n j a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a (SysRead.Post i s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨pending,n,cert⟩ := PhysLocal.Kernel.Proofs.Direct.SlotModel.SysRead.Secure.sys_readTameP
    ready.world Ci h st ctx fs arg
  have pos : pending = false → 0 < n := by
    rintro rfl
    rcases n with _ | n
    · cases cert with
      | done p =>
        change SysRead.Post i s ret (view a) (view a) at p
        exact absurd (p.back.pc.symm.trans h.pc) hret
    · omega
  have code := ATrackTP.trapCodeR (e := e) (sig := sig) cert
  have plan := followCodeK (I := fun _ _ => True) (i := j) code (Trap.handler (sig := sig) he)
    ready seg (.refl _) (.refl _) (UserCopy.Bulk.slotStores.protects ready.world true i)
    Direct.HighCert.Policy.none trivial (fun p => TameKcR.pause p fun _ hp => hp.nmi) kc
  refine extendReadPlain (C := C) (pending := pending) (n := n)
    (Q := SysRead.Post i s ret (view a)) .phys (Trap.handler he)
    (UserCopy.Bulk.slotStores.protects ready.world true i) ReadRowCheck.toR ?_ pos
  refine Resume.PlanCost.weaken (Resume.PlanCost.map plan
    (fun _ _ _ _ _ step => CodeCheck.readRowsR ready.world .phys step)) ?_
  rintro _ _ ⟨⟨_,res⟩,code⟩
  exact ⟨res,code⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
