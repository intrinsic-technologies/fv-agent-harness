import Kernel.Proofs.RunGuardRecurringReject

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick)
open SlotModel (ReleaseVisit)
open SlotModel.ProcessRun (OrphanEntry releaseCost)
open SlotModel.FaultDispatch (CleanupStep cleanupCost)
open UserMap (cr3Addr)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k l : Nat} {i : Fin 16} {ret : Addr}

structure RejectedOrphan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (ret : Addr) (k : Nat) (x : PlatformState)
    (cost t : Nat) (z : PlatformState) : Prop where
  history : ∃ l y j c, RejectedExit w e sig b i ret k x l y ∧
    ReleaseVisit w e sig i i 0x123ff00 0x200dc1 l y j c ∧
    memLoad c.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i ∧
    Span e sig (CleanupStep w e sig) l y t z ∧
    j + cleanupCost y.cpu.external i i ≤ t ∧
    OrphanEntry w e i 0x123ff00 0x200dc1 y z ∧
    cost = 150 + (releaseCost (view y) i 0x123ff00 + cleanupCost y.cpu.external i i)
  checked : Span e sig (CheckedTick w e sig b) k x t z
  elapsed : k+cost ≤ t
  outer : memLoad z.cpu.external 0x123ff48 64 = 0x2071d0
  registered : RunService.Registration e sig b t z
  covered : CoveredPrefix e sig b t
  actual : traceWith e sig b t = z

theorem rejectedOuter {z : PlatformState} (h : RejectedExit w e sig b i ret k x l y)
    (out : OrphanEntry w e i 0x123ff00 0x200dc1 y z) :
    memLoad z.cpu.external 0x123ff48 64 = 0x2071d0 := by
  refine Eq.trans (out.stack.load ?_) h.exit.outer
  unfold Inside Window
  simp only [BitVec.reduceToNat]
  exact ⟨by decide,by decide,fun _ lo hi => ⟨by omega,by omega⟩⟩

end Kernel.Proofs.Direct.RunGuardCold
