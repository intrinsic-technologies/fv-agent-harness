import Kernel.Proofs.UserFaultDecisionRich
import Kernel.Proofs.RunGuardAnswerDescent
import Kernel.Proofs.RunGuardAnswerExitKeep
import Kernel.Proofs.UserFaultExitPeers

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick)
open SlotModel (ReleaseVisit)
open SlotModel.FaultDispatch (Context Resources ExitStack ExitMachine CleanupStep cleanupCost
  IdleControl dispatchCheckedTick exitLive)
open SlotModel.FaultDispatch.RolesCut (TrapScanStep)
open SlotModel.ProcessRun (releaseCost releasedRam OrphanEntry exitStatus)
open SlotModel.FsRecovery.Close (UsedAt Retains)
open SlotModel.SysTransition (BadStart Reschedule RestoreRoot)
open SlotModel.Schedule (RoundEntry scanFirst)
open UserMap (cr3Addr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b f g c z u d : PlatformState} {m j t n q : Nat} {i : Fin 16}

structure TrapSweep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (m : Nat) (g : PlatformState) (t : Nat) (z : PlatformState) : Prop where
  history : ∃ j c, ReleaseVisit w e sig i i 0x123ff00 0x200dc1 m g j c ∧
    m + releaseCost (view g) i 0x123ff00 ≤ j ∧
    Retains g.cpu.external c.cpu.external ∧ Span e sig (ReleaseTick w e sig g i) m g j c ∧
    (∀ r, UsedAt c.cpu.external r → UsedAt (releasedRam (view g) i 0x123ff00) r) ∧
    Span e sig (SlotModel.FaultDispatch.PrepCleanup.Tick w e sig) j c t z ∧
    j + cleanupCost g.cpu.external i i ≤ t
  path : Span e sig (CleanupStep w e sig) m g t z
  out : OrphanEntry w e i 0x123ff00 0x200dc1 g z

structure TrapReaped (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (m : Nat) (g : PlatformState) (q : Nat) (d : PlatformState) : Prop where
  history : ∃ t z n u, TrapSweep w e sig i m g t z ∧
    Span e sig (TrapScanStep w e sig) t z n u ∧
    t + (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 z.cpu.external + 5)) ≤ n ∧
    Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i (exitStatus (view g)))
      u.cpu.external ∧ Span e sig (IdleControl w e sig) n u q d ∧
    n + 11 ≤ q ∧ Frame Inputs u.cpu.external d.cpu.external
  ctx : Context w e d
  cr3 : d.cpu.CR3 = c6iMetalLayout.kernelPml4
  root : RestoreRoot d.cpu.external none
  entry : RoundEntry 0x2071d0 (view d)
  live : ∀ v, Transport.live KernelLinkMap.pinned d v ↔
    v ≠ i ∧ Transport.live KernelLinkMap.pinned g v

theorem TrapReaped.path (h : TrapReaped w e sig i m g q d) :
    Span e sig (CleanupStep w e sig) m g q d := by
  obtain ⟨_,_,_,_,s,scan,_,_,tail,_⟩ := h.history
  exact (s.path.trans (scan.map fun _ _ _ _ _ hit => TrapScanStep.cleanup hit)).trans
    (tail.map fun _ _ _ _ _ hit => CleanupStep.trap hit.1.1.1)

theorem TrapReaped.decrease (h : TrapReaped w e sig i m g q d)
    {x : PlatformState} (present : Transport.live KernelLinkMap.pinned x i)
    (before : ∀ v, Transport.live KernelLinkMap.pinned g v → Transport.live KernelLinkMap.pinned x v) :
    alive d < alive x := by
  have sub (v : Fin 16) (live : Transport.live KernelLinkMap.pinned d v) :
      v ≠ i ∧ Transport.live KernelLinkMap.pinned x v := by
    obtain ⟨ne,was⟩ := (h.live v).mp live
    exact ⟨ne,before v was⟩
  exact (countAlive.drop (d := d) present sub (List.finRange 16)).2 (List.mem_finRange i)

end Kernel.Proofs.Direct.RunGuardCold
