import Kernel.Proofs.ProcessFilesTrap
import Kernel.Proofs.ProcessFilesReadSites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Files
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {a : PlatformState} {ret s : Addr} {k j : Nat} {i : Fin 16}

theorem readTrapPlan
    (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e a)
    (seg : Trap.Segments a) (Ci : C → i ≠ 0)
    (h : SysRead.Caller s ret (view a)) (st : SysRead.Stack s)
    (ctx : SysRead.Resident a.cpu.external i) (fs : SysRead.Files w a.cpu.external)
    (arg : (view a).regs[7] = Transport.proc KernelLinkMap.pinned i) (hret : ret ≠ 0x202520)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ CopyGuard.Caller.PlanCost ProcessFiles.Ordinary.test e sig
      (CodeCheck (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig
        (WithRx (TameKcS C (NonRow PhysKeep) (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig))) n j a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a (SysRead.Post i s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨pending,steps,body⟩ := Kernel.Proofs.FileReplay.Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Secure.sys_readTameC ready.world Ci h st ctx fs arg
  have full : ∃ n, HighCert.FileTrack (CopyGuard.Entry i) w C (NonRow PhysKeep)
      (fun _ => False) (UserCopy.Bulk.slotStores true i) n (view a)
      (SysRead.Post i s ret (view a)) := by
    cases pending
    · exact ⟨steps,HighCert.FileTrack.mono body fun _ hp => hp.1⟩
    refine ⟨steps+16,HighCert.FileTrack.bind (k := 16) (HighCert.FileTrack.mono (K' := NonRow PhysKeep) body (fun _ hp => hp.1)) ?_⟩
    intro z stop
    unfold SysRead.ReadStop at stop
    rw [ite_eq_left rfl] at stop
    obtain ⟨p,len,sp,back,x,pc,ptr,bx,_,_,_,call,stack,rsp,words,done⟩ := stop
    refine HighCert.FileTrack.weaken
      (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.SysRead.consume_ringTameP
        (p := p) (n := len) call stack pc rsp words ptr bx) ?_
    exact fun y q => done y q.1 q.2.1
  obtain ⟨n,cert⟩ := full
  have pos : 0 < n := by
    rcases n with _ | n
    · cases cert with
      | done p => exact absurd (p.back.pc.symm.trans h.pc) hret
    · omega
  refine ⟨n,pos,(followCodeUK (I := fun _ _ => True) (i := j)
    (fileTrapCode (e := e) (sig := sig) cert) (Trap.handler (sig := sig) he)
    ready seg (.refl _) (.refl _) (UserCopy.Bulk.slotStores.protects ready.world true i)
    Direct.HighCert.Policy.none trivial (fun p => TameKcS.pause p fun _ hp => PhysKeep.nmi hp.1)
    kc).weaken ?_⟩
  rintro _ _ ⟨⟨_,res⟩,code⟩
  exact ⟨res,code⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.Files
