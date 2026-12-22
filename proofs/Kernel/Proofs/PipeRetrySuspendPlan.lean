import Kernel.Proofs.PipeRetrySuspendRead
import Kernel.Proofs.VisitReadFreshAccess

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessPipeCall (target)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a : PlatformState} {ret s : Addr} {j : Nat} {i : Fin 16}

theorem suspendedReadPlan (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e a)
    (seg : Trap.Segments a) (h : SysRead.Caller s ret (view a)) (st : SysRead.Stack s)
    (ctx : SysRead.Resident a.cpu.external i) (fs : SysRead.Files w a.cpu.external)
    (arg : (view a).regs[7] = Transport.proc KernelLinkMap.pinned i) (hret : ret ≠ 0x202520)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) (zero : i = 0) :
    ∃ len, len ≤ SysRead.count (view a) ∧ ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (RunGuardCold.Fresh.VisitRead.BodyCode (i ≠ 0) (NonRow PhysKeep)
        (target a.cpu.external i a.cpu.GPR[2] len) w e sig) n j a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a (SysRead.Post i s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨len,le,n,cert⟩ := SysRead.Suspended.body (C := i ≠ 0) ready.world id h st ctx fs arg
  have pos : 0 < n := by
    rcases n with _ | n
    · cases cert with
      | done p => exact absurd (p.back.pc.symm.trans h.pc) hret
    · omega
  have safe : Direct.HighCert.Protects w (target a.cpu.external i a.cpu.GPR[2] len) := by
    rintro q v ⟨_,_,hit⟩
    exact UserCopy.Bulk.slotStores.protects ready.world true i q v ⟨rfl,userByteAddress_in_slot hit⟩
  have path := followCodeXK (I := fun _ _ => True) (i := j)
    (ATrackC.trapCodeX (e := e) (sig := sig) cert) (Trap.handler (sig := sig) he)
    ready seg (.refl _) (.refl _) safe Direct.HighCert.Policy.none trivial
    (fun p => TameKcR.pause p fun _ hp => PhysKeep.nmi hp.1) kc
  refine ⟨len,le,n,pos,(path.weaken ?_).map ?_⟩
  · rintro _ _ ⟨⟨_,res⟩,code⟩
    exact ⟨res,code⟩
  · rintro _ _ _ _ _ ⟨⟨ctl,ch,rx⟩,skip⟩
    exact ⟨⟨ctl,⟨ch,fun ne => (ne zero).elim⟩,rx⟩,skip⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
