import Kernel.Proofs.RunGuardAnswerChannels
import Kernel.Proofs.PrepCleanupOrphan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick UserResources)
open Schedule (Logged)
open SlotModel (KernelChecked ReleaseVisit)
open SlotModel.ProcessRun (releaseCost OrphanEntry)
open SlotModel.FaultDispatch (CleanupStep cleanupCost)
open SlotModel.FaultDispatch.PrepCleanup (Tick)
open SlotModel.FsRecovery.Close (Retains UsedAt)
open RunService (FlagSkip)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

structure AnswerSweep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (l : Nat) (y : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  visit : ReleaseVisit w e sig i i 0x123ff00 0x200dc1 l y j c
  kept : Retains y.cpu.external c.cpu.external
  journal : Span e sig (AnswerChannels.Pass (UsedAt c.cpu.external)) l y j c
  service : Span e sig (fun r a f o => CleanupStep w e sig r a f o ∧ FlagSkip e sig r a f o)
    l y j c

structure SweepScan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (ret : Addr) (k : Nat) (x : PlatformState)
    (y : PlatformState) (j : Nat) (c : PlatformState) (t : Nat) (z : PlatformState) : Prop where
  orphan : RejectedOrphan w e sig b i ret k x
    (150 + (releaseCost (view y) i 0x123ff00 + cleanupCost y.cpu.external i i)) t z
  unmap : Span e sig (Tick w e sig) j c t z
  bound : j + cleanupCost y.cpu.external i i ≤ t
  entry : OrphanEntry w e i 0x123ff00 0x200dc1 y z

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y c z : PlatformState} {i : Fin 16} {ret : Addr} {k l j t : Nat}

theorem SweepScan.files (s : SweepScan w e sig b i ret k x y j c t z) :
    Span e sig AnswerChannels.Fixed j c t z :=
  s.unmap.map fun _ _ _ _ _ step =>
    ⟨.inl (step.frame.mono fun _ hp => .inl hp),step.kept.skip,step.files⟩

theorem SweepScan.service (s : SweepScan w e sig b i ret k x y j c t z)
    (h : AnswerSweep w e sig i l y j c) :
    Span e sig (fun r a f o => CleanupStep w e sig r a f o ∧ FlagSkip e sig r a f o) l y t z :=
  h.service.trans (s.unmap.map fun _ _ _ _ _ step =>
    ⟨step.kept.cleanup,.ofBefore step.beforeStore⟩)

end Kernel.Proofs.Direct.RunGuardCold
