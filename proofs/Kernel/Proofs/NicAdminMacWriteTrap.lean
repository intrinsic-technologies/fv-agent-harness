import Kernel.Proofs.ProcessPipeCallWriteGuard
import Kernel.Proofs.NicAdminMacWritePos
import Kernel.Proofs.SysTransitionTrapOrigin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {i : Fin 16} {s ret : Addr} {k : Nat}

theorem writeTrapPlanK {C : Prop} (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (Ci : C → i ≠ 0) (src : DwordCompare.Write.Source w i s ret (view b))
    (calls : DwordCompare.Write.FileCallsTameP w C (view b) i s ret)
    (ready : HighCert.Ready w e b) (seg : Trap.Segments b)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (CodeCheck (fun _ => False) (HighCopy.PoolLog w) w e sig
        (WithRows (TameKcR C (NonRow ParkKeep) e sig) w e sig k b)) n k b (fun _ c =>
      HighCert.TrapResult (fun _ => False) w e b (DwordCompare.Write.RawPost w (view b) i s ret) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,pos,t⟩ := assembleWriteP (e := e) (sig := sig) src ParkKeep.writeAvoid
    (DwordCompare.Write.sys_writeSplitP hw Ci src calls)
  refine ⟨n,pos,Resume.PlanCost.map ((followCodeK (i := k) t (Trap.handler he)
    ready seg (.refl _) (.refl _) (HighCopy.PoolLog.protects hw) Direct.HighCert.Policy.none trivial
    (fun p => .inl (TameKcR.pause p (fun _ hp => hp.nmi))) kc).weaken fun h => ⟨h.1.2,h.2⟩) ?_⟩
  intro _ _ _ _ _ h
  exact ⟨⟨h.1.1,ParkKeep.writeRows hw h.1.1.1 h.1.2⟩,h.2⟩

theorem writeTrapPlanRaw {C : Prop} (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (Ci : C → i ≠ 0) (src : DwordCompare.Write.Source w i s ret (view b))
    (calls : DwordCompare.Write.FileCallsTameP w C (view b) i s ret)
    (ready : HighCert.Ready w e b) (seg : Trap.Segments b) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (CodeCheck (fun _ => False) (HighCopy.PoolLog w) w e sig
        (WithRows (TameKcR C (NonRow ParkKeep) e sig) w e sig k b)) n k b (fun _ c =>
      HighCert.TrapResult (fun _ => False) w e b (DwordCompare.Write.RawPost w (view b) i s ret) c) := by
  obtain ⟨n,pos,t⟩ := assembleWriteP (e := e) (sig := sig) src ParkKeep.writeAvoid
    (DwordCompare.Write.sys_writeSplitP hw Ci src calls)
  refine ⟨n,pos,Resume.PlanCost.map ((followCode (i := k) t (Trap.handler he)
    ready seg (.refl _) (.refl _) (HighCopy.PoolLog.protects hw) Direct.HighCert.Policy.none trivial
    (fun p => .inl (TameKcR.pause p (fun _ hp => hp.nmi)))).weaken fun h => h.2) ?_⟩
  intro _ _ _ _ _ h
  exact ⟨⟨h.1.1,ParkKeep.writeRows hw h.1.1.1 h.1.2⟩,h.2⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
