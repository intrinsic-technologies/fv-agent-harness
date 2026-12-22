import Kernel.Proofs.ProcessSwitchServiceSimd
import Kernel.Proofs.ProcessSwitchServiceMemory
import Kernel.Proofs.ProcessSwitchServiceTables

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option backward.isDefEq.lazyWhnfCore true

theorem ImageCuts.serviceReturn {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {k j l : Nat}
    (cuts : ImageCuts) (boot : Booted pin w e b) (first : FirstUser (traceWith e sig b) k)
    (kj : k ≤ j) (cov : CoveredPrefix e sig b l)
    (next : ProcessView.Next (traceWith e sig b) 0 j l)
    (call : ProcessView.Call pin (traceWith e sig b) 0 j)
    (nr : ProcessView.nr (traceWith e sig b) j ∈ [0,1,25,32,33,34,35])
    (mapped : ProcessView.nr (traceWith e sig b) j = 0 →
      ∀ d < min (regRdx (traceWith e sig b j).cpu).toNat 4096, ∃ p,
        userByteAddress (traceWith e sig b j).cpu.external 0
          ((regRsi (traceWith e sig b j).cpu).toNat+d) true p) :
    ServiceCallResume (traceWith e sig b) 0 j l := by
  obtain ⟨regs,allowed⟩ := serviceRegisters boot first kj cov next call nr
  have fp := cuts.serviceSimd boot cov next call allowed
  have tables := serviceTables cuts boot cov next call allowed
  have bytes := serviceMemory boot first kj cov next call nr mapped
  have plain : ProcessView.nr (traceWith e sig b) j ∉ [18,19,20] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed ⊢
    omega
  refine .inl ⟨regs,fp,?_⟩
  rw [ite_eq_right plain]
  refine ⟨tables,?_,bytes⟩
  intro v wr p
  have tree := (ProcessBoundary.ready boot (cov.mono (Nat.le_of_lt next.order))
    next.start).slot.image.slots 0
  have walk := tree.holds.walk_frame tables
  have same : walkUserVa (traceWith e sig b l).cpu.external (c6iMetalLayout.slotPml4 0) v =
      walkUserVa (traceWith e sig b j).cpu.external (c6iMetalLayout.slotPml4 0) v := by
    unfold walkUserVa
    cases vaIndices v with
    | mk a rest =>
      rcases rest with ⟨b',c,d⟩
      exact walk a b' c d
  unfold userByteAddress
  rw [same]

end Kernel.Proofs.Direct.ProcessSwitch
