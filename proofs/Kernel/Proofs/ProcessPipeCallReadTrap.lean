import Kernel.Proofs.ProcessPipeCallReadBody
import Kernel.Proofs.NicAdminMacTrapXK

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessPipeCall (readSize ReadRangeKeep readRangeBody target Response Bounded)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {a : PlatformState} {ret s : Addr} {j : Nat} {i p : Fin 16} {o : Fin 128}

theorem readRangePlan (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e a)
    (seg : Trap.Segments a) (Ci : C → i ≠ 0)
    (h : SysRead.Caller s ret (view a)) (st : SysRead.Stack s)
    (ctx : SysRead.Resident a.cpu.external i)
    (arg : (view a).regs[7] = Transport.proc KernelLinkMap.pinned i) (hret : ret ≠ 0x202520)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS)
    (used : SysRead.Used i (view a) o) (kind : SysRead.tag a.cpu.external o = 3)
    (obj : (SysRead.object a.cpu.external o).toNat = p.val) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (CodeCheck (fun _ => False)
        (target a.cpu.external i a.cpu.GPR[2] (readSize (view a) i p)) w e sig
        (WithRx (TameKcR C (ReadRangeKeep (readSize (view a) i p)) e sig))) n j a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a
        (fun y => SysRead.Post i s ret (view a) y ∧ Response i p s ret (view a) y ∧
          Bounded a.cpu.GPR[1] y.regs[0]) c ∧ Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,cert⟩ := readRangeBody ready.world Ci h st ctx arg used kind obj
  have pos : 0 < n := by
    rcases n with _ | n
    · cases cert with
      | done out => exact absurd (out.1.back.pc.symm.trans h.pc) hret
    · omega
  have safe : Direct.HighCert.Protects w
      (target a.cpu.external i a.cpu.GPR[2] (readSize (view a) i p)) := by
    rintro q v ⟨_,_,hit⟩
    exact UserCopy.Bulk.slotStores.protects ready.world true i q v ⟨rfl,userByteAddress_in_slot hit⟩
  refine ⟨n,pos,(followCodeXK (I := fun _ _ => True) (i := j)
    (ATrackC.trapCodeX (e := e) (sig := sig) cert) (Trap.handler (sig := sig) he)
    ready seg (.refl _) (.refl _) safe Direct.HighCert.Policy.none trivial
    (fun p => TameKcR.pause p fun _ hp => PhysKeep.nmi hp.1) kc).weaken ?_⟩
  rintro _ _ ⟨⟨_,res⟩,code⟩
  exact ⟨res,code⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
