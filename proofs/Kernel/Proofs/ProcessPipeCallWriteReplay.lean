import Kernel.Proofs.UserCopyCallerWrite
import Kernel.Proofs.UserCopyCallerSite
import Kernel.Proofs.ProcessPipeCallWriteGuard

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

section
variable [Kernel.Proofs.NetworkConfig]
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {a : PlatformState} {ret s : Addr} {k : Nat} {i : Fin 16}

theorem guardedWriteTrapPlanSK
    (interpret : StackCopy.Certifies (CopyGuard.Caller.handler i) (CopyGuard.Entry i)
      Trap.Segments w (fun _ => False) e sig) {C : Prop} (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (Ci : C → i ≠ 0) (src : DwordCompare.Write.Source w i s ret (view a))
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (CodeCheck (fun _ => False) (HighCopy.PoolLog w) w e sig
        (WithRx (WithRows (TameKcS C (NonRow PhysKeep) (fun _ => False) (HighCopy.PoolLog w) w e sig) w e sig k a))) n k a (fun _ c =>
      HighCert.TrapResult (fun _ => False) w e a (DwordCompare.Write.RawPost w (view a) i s ret) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,pos,t⟩ := assembleWriteU (e := e) (sig := sig) src PhysKeep.writeAvoid
    (Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.SysTransition.sys_writeS (C := C) hw Ci src)
  refine ⟨n,pos,CopyGuard.Caller.PlanCost.map ((followCodeUK (i := k) t (Trap.handler he)
    ready seg (.refl _) (.refl _) (HighCopy.PoolLog.protects hw) Direct.HighCert.Policy.none trivial
    (fun p => .inl (TameKcS.pause p (fun _ hp => PhysKeep.nmi hp))) kc interpret).weaken
      fun h => ⟨h.1.2,h.2⟩) ?_⟩
  intro _ _ _ _ _ h
  exact ⟨⟨h.1.1,⟨WriteSlots.rows hw (fun _ hp => hp.phys) h.1.1.1 h.1.2.1,h.1.2.2⟩⟩,h.2⟩

theorem guardedWriteTrapPlanSK0
    (interpret : StackCopy.Certifies (CopyGuard.Caller.handler i) (CopyGuard.Entry i)
      Trap.Segments w (fun _ => False) e sig) {C : Prop} (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (Ci : C → i ≠ 0) (src : DwordCompare.Write.Source w i s ret (view a))
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ CopyGuard.Caller.PlanCost (CopyGuard.Caller.handler i) e sig (CodeCheck (fun _ => False) (HighCopy.PoolLog w) w e sig
        (WithRx (WithRows (TameKcS C (NonRow PhysKeep0) (fun _ => False) (HighCopy.PoolLog w) w e sig) w e sig k a))) n k a (fun _ c =>
      HighCert.TrapResult (fun _ => False) w e a (DwordCompare.Write.RawPost w (view a) i s ret) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,pos,t⟩ := assembleWriteU (e := e) (sig := sig) src PhysKeep0.writeAvoid
    (Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.SysTransition.sys_writeS0 (C := C) hw Ci src)
  refine ⟨n,pos,CopyGuard.Caller.PlanCost.map ((followCodeUK (i := k) t (Trap.handler he)
    ready seg (.refl _) (.refl _) (HighCopy.PoolLog.protects hw) Direct.HighCert.Policy.none trivial
    (fun p => .inl (TameKcS.pause p (fun _ hp => PhysKeep0.nmi hp))) kc interpret).weaken
      fun h => ⟨h.1.2,h.2⟩) ?_⟩
  intro _ _ _ _ _ h
  exact ⟨⟨h.1.1,⟨WriteSlots.rows hw (fun _ hp => hp.phys0) h.1.1.1 h.1.2.1,h.1.2.2⟩⟩,h.2⟩

end

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState}
  {i : Fin 16} {s ret : Addr} {k : Nat}

variable [Kernel.Proofs.NetworkConfig]

theorem _root_.Kernel.Proofs.Direct.CopyGuard.writeTrapPlanSK {C : Prop} (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (Ci : C → i ≠ 0) (src : DwordCompare.Write.Source w i s ret (view a))
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (CopyGuard.WithSite e sig i (CodeCheck (fun _ => False) (HighCopy.PoolLog w) w e sig
        (WithRx (WithRows (TameKcS C (NonRow PhysKeep) (fun _ => False) (HighCopy.PoolLog w) w e sig) w e sig k a)))) n k a (fun _ c =>
      HighCert.TrapResult (fun _ => False) w e a (DwordCompare.Write.RawPost w (view a) i s ret) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) :=
  guardedWriteTrapPlanSK (CopyGuard.Caller.trap (Trap.handler he))
    he hw Ci src ready seg kc

theorem _root_.Kernel.Proofs.Direct.CopyGuard.writeTrapPlanSK0 {C : Prop} (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (Ci : C → i ≠ 0) (src : DwordCompare.Write.Source w i s ret (view a))
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (CopyGuard.WithSite e sig i (CodeCheck (fun _ => False) (HighCopy.PoolLog w) w e sig
        (WithRx (WithRows (TameKcS C (NonRow PhysKeep0) (fun _ => False) (HighCopy.PoolLog w) w e sig) w e sig k a)))) n k a (fun _ c =>
      HighCert.TrapResult (fun _ => False) w e a (DwordCompare.Write.RawPost w (view a) i s ret) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) :=
  guardedWriteTrapPlanSK0 (CopyGuard.Caller.trap (Trap.handler he))
    he hw Ci src ready seg kc

end Kernel.Proofs.Direct.SlotModel.SysTransition
