import Kernel.Proofs.UserCopyCallerRead
import Kernel.Proofs.ProcessPipeCallWriteReplay
import Kernel.Proofs.UserCopyCallerHandler

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {a : PlatformState} {ret s : Addr} {k j : Nat} {i : Fin 16}

theorem guardedReadTrapPlanXKS
    (interpret : StackCopy.Certifies (CopyGuard.Caller.handler i) (CopyGuard.Entry i)
      Trap.Segments w (fun _ => False) e sig) (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e a)
    (seg : Trap.Segments a) (Ci : C → i ≠ 0)
    (h : SysRead.Caller s ret (view a)) (st : SysRead.Stack s)
    (ctx : SysRead.Resident a.cpu.external i) (fs : SysRead.Files w a.cpu.external)
    (arg : (view a).regs[7] = Transport.proc KernelLinkMap.pinned i) (hret : ret ≠ 0x202520)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig
      (CodeCheck (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig
        (WithRx (WithRows (TameKcS C (NonRow PhysKeep) (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig) w e sig j a))) n j a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a (SysRead.Post i s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨pending,n,cert⟩ := Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Secure.sys_readTameC ready.world Ci h st ctx fs arg
  have pos : pending = false → 0 < n := by
    rintro rfl
    rcases n with _ | n
    · cases cert with
      | done p =>
        change SysRead.Post i s ret (view a) (view a) at p
        exact absurd (p.back.pc.symm.trans h.pc) hret
    · omega
  have plan := followCodeUK (I := fun _ _ => True) (i := j)
    (ATrackUS.trapCodeS (e := e) (sig := sig) cert) (Trap.handler (sig := sig) he)
    ready seg (.refl _) (.refl _) (UserCopy.Bulk.slotStores.protects ready.world true i)
    Direct.HighCert.Policy.none trivial (fun p => TameKcS.pause p fun _ hp => PhysKeep.nmi hp)
    kc interpret
  refine extendRead (C := C) (pending := pending) (n := n)
    (Q := SysRead.Post i s ret (view a)) .phys (Trap.handler he)
    (UserCopy.Bulk.slotStores.protects ready.world true i) interpret.other (fun step => step) ?_ pos
  refine CopyGuard.Caller.PlanCost.weaken (CopyGuard.Caller.PlanCost.map plan
    (fun _ _ _ _ _ step => CodeCheck.readRows ready.world .phys step)) ?_
  rintro _ _ ⟨⟨_,res⟩,code⟩
  exact ⟨res,code⟩

theorem guardedReadTrapPlanXKS0
    (interpret : StackCopy.Certifies (CopyGuard.Caller.handler i) (CopyGuard.Entry i)
      Trap.Segments w (fun _ => False) e sig) (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e a)
    (seg : Trap.Segments a) (Ci : C → i ≠ 0)
    (h : SysRead.Caller s ret (view a)) (st : SysRead.Stack s)
    (ctx : SysRead.Resident a.cpu.external i) (fs : SysRead.Files w a.cpu.external)
    (arg : (view a).regs[7] = Transport.proc KernelLinkMap.pinned i) (hret : ret ≠ 0x202520)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig
      (CodeCheck (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig
        (WithRx (WithRows (TameKcS C (NonRow PhysKeep0) (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig) w e sig j a))) n j a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a (SysRead.Post i s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨pending,n,cert⟩ := Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Secure0.sys_readTameC ready.world Ci h st ctx fs arg
  have pos : pending = false → 0 < n := by
    rintro rfl
    rcases n with _ | n
    · cases cert with
      | done p =>
        change SysRead.Post i s ret (view a) (view a) at p
        exact absurd (p.back.pc.symm.trans h.pc) hret
    · omega
  have plan := followCodeUK (I := fun _ _ => True) (i := j)
    (ATrackUS.trapCodeS (e := e) (sig := sig) cert) (Trap.handler (sig := sig) he)
    ready seg (.refl _) (.refl _) (UserCopy.Bulk.slotStores.protects ready.world true i)
    Direct.HighCert.Policy.none trivial (fun p => TameKcS.pause p fun _ hp => PhysKeep0.nmi hp)
    kc interpret
  refine extendRead (C := C) (pending := pending) (n := n)
    (Q := SysRead.Post i s ret (view a)) .phys0 (Trap.handler he)
    (UserCopy.Bulk.slotStores.protects ready.world true i) interpret.other (fun step => step) ?_ pos
  refine CopyGuard.Caller.PlanCost.weaken (CopyGuard.Caller.PlanCost.map plan
    (fun _ _ _ _ _ step => CodeCheck.readRows ready.world .phys0 step)) ?_
  rintro _ _ ⟨⟨_,res⟩,code⟩
  exact ⟨res,code⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
