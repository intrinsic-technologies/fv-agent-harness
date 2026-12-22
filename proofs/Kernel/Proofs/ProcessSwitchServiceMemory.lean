import Kernel.Proofs.ProcessSwitchServiceBytes
import Kernel.Proofs.SlotModelNetwork

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option backward.isDefEq.lazyWhnfCore true

theorem serviceMemory {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {k j l : Nat}
    (boot : Booted pin w e b) (first : FirstUser (traceWith e sig b) k)
    (kj : k ≤ j) (cov : CoveredPrefix e sig b l)
    (next : ProcessView.Next (traceWith e sig b) 0 j l)
    (call : ProcessView.Call pin (traceWith e sig b) 0 j)
    (nr : ProcessView.nr (traceWith e sig b) j ∈ [0,1,25,32,33,34,35])
    (mapped : ProcessView.nr (traceWith e sig b) j = 0 →
      ∀ d < min (regRdx (traceWith e sig b j).cpu).toNat 4096, ∃ p,
        userByteAddress (traceWith e sig b j).cpu.external 0
          ((regRsi (traceWith e sig b j).cpu).toNat+d) true p) :
    ∀ x, (c6iMetalLayout.slotRange 0).contains x →
      ¬ ProcessView.output (traceWith e sig b j) 0 x →
      PhysicalMemory.read (traceWith e sig b l).cpu.external x =
        PhysicalMemory.read (traceWith e sig b j).cpu.external x := by
  intro x region excluded
  have start := cov.mono next.order
  obtain ⟨entry,n,ip,issued⟩ := ProcessBoundary.issued boot start call
  have sim := ProcessBoundary.replay (sig := sig) boot
  have edge : PhysicalMemory.read (traceWith e sig b (j+1)).cpu.external x =
      PhysicalMemory.read (traceWith e sig b j).cpu.external x := by
    rw [sim.state start,sim.state (cov.mono (Nat.le_of_lt next.order)),issued.call.result]
    exact SlotModel.SysTransition.callSlot entry.here.boot.1
      entry.src.user.cpu.conditions.precise e (sig j) n ip 0 x region
  suffices keep : ∀ t, j < t → t ≤ l →
      PhysicalMemory.read (traceWith e sig b t).cpu.external x =
        PhysicalMemory.read (traceWith e sig b j).cpu.external x from
    keep l next.order (Nat.le_refl _)
  intro t
  induction t with
  | zero => intro jt; omega
  | succ t ih =>
    intro jt tl
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ jt) with eq | lt
    · subst t
      exact edge
    have away : ProcessView.Away (traceWith e sig b) 0 j (t+1) :=
      fun a ja at' => next.away a ja (Nat.lt_of_lt_of_le at' tl)
    exact (serviceStep boot (cov.mono tl) first kj lt next.start away call region excluded nr
      mapped).trans (ih lt (Nat.le_trans (Nat.le_succ t) tl))

end Kernel.Proofs.Direct.ProcessSwitch
