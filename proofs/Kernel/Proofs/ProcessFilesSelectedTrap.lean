import Kernel.Proofs.ProcessFilesTrap
import Kernel.Proofs.ProcessFilesSelectedRead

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

theorem selectedReadTrapPlan
    (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e a)
    (seg : Trap.Segments a) (Ci : C → i ≠ 0)
    (h : SysRead.Caller s ret (view a)) (st : SysRead.Stack s)
    (ctx : SysRead.Resident a.cpu.external i) (fs : SysRead.Files w a.cpu.external)
    (arg : (view a).regs[7] = Transport.proc KernelLinkMap.pinned i) (hret : ret ≠ 0x202520)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS)
    {d : Fin 32} {o : Fin 128} (fd : (view a).regs[6] = bump d.val)
    (slot : (memLoad (view a).ram (Transport.fdAddr KernelLinkMap.pinned i d) 16).toNat = o.val+1)
    (kind : SysRead.tag (view a).ram o = 1 ∨ SysRead.tag (view a).ram o = 2) :
    ∃ n, 0 < n ∧ CopyGuard.Caller.PlanCost ProcessFiles.Ordinary.test e sig
      (CodeCheck (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig
        (WithRx (TameKcS C PhysKeep (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig))) n j a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a (SysRead.SelectedRead i o s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,cert⟩ := SysRead.selectedRead ready.world Ci h st ctx fs arg fd slot kind
  have pos : 0 < n := by
    rcases n with _ | n
    · cases cert with
      | done p => exact absurd (p.1.back.pc.symm.trans h.pc) hret
    · omega
  refine ⟨n,pos,(followCodeUK (I := fun _ _ => True) (i := j)
    (fileTrapCode (e := e) (sig := sig) cert) (Trap.handler (sig := sig) he)
    ready seg (.refl _) (.refl _) (UserCopy.Bulk.slotStores.protects ready.world true i)
    Direct.HighCert.Policy.none trivial (fun p => TameKcS.pause p fun _ hp => PhysKeep.nmi hp)
    kc).weaken ?_⟩
  rintro _ _ ⟨⟨_,res⟩,code⟩
  exact ⟨res,code⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.Files
