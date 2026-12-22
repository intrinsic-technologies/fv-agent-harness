import Kernel.Proofs.NicAdminMacWriteSlot
import Kernel.Proofs.RunServiceRamfsWriteServiceFrame

namespace Kernel.Proofs.Direct.SlotModel.HighCert
tames_read SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal0.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.sys_writeSplitP
tames_read SlotModel.RamfsWrite.fileCallsTameX0
end Kernel.Proofs.Direct.SlotModel.HighCert

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState}
  {i : Fin 16} {s ret : Addr} {k : Nat} {x : View}

theorem sys_writeS0 {C : Prop} (hw : valid w) (Ci : C → i ≠ 0)
    (src : DwordCompare.Write.Source w i s ret x) :
    DwordCompare.Write.SplitWrite (HighCert.ATrackS w C PhysKeep0 (fun _ => False) (HighCopy.PoolLog w))
      w x i s ret :=
    StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal0.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.sys_writeSplitP
      hw Ci src (StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.RamfsWrite.fileCallsTameX0 hw C src)

variable [Kernel.Proofs.NetworkConfig]

theorem writeTrapPlanSK0 {C : Prop} (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (Ci : C → i ≠ 0) (src : DwordCompare.Write.Source w i s ret (view a))
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (CodeCheck (fun _ => False) (HighCopy.PoolLog w) w e sig
        (WithRx (WithRows (TameKcS C (NonRow PhysKeep0) (fun _ => False) (HighCopy.PoolLog w) w e sig) w e sig k a))) n k a (fun _ c =>
      HighCert.TrapResult (fun _ => False) w e a (DwordCompare.Write.RawPost w (view a) i s ret) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,pos,t⟩ := assembleWriteS (e := e) (sig := sig) src PhysKeep0.writeAvoid
    (sys_writeS0 (C := C) hw Ci src)
  refine ⟨n,pos,Resume.PlanCost.map ((followCodeXK (i := k) t (Trap.handler he)
    ready seg (.refl _) (.refl _) (HighCopy.PoolLog.protects hw) Direct.HighCert.Policy.none trivial
    (fun p => .inl (TameKcS.pause p (fun _ hp => PhysKeep0.nmi hp))) kc).weaken
      fun h => ⟨h.1.2,h.2⟩) ?_⟩
  intro _ _ _ _ _ h
  exact ⟨⟨h.1.1,⟨WriteSlots.rows hw (fun _ hp => hp.phys0) h.1.1.1 h.1.2.1,h.1.2.2⟩⟩,h.2⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
