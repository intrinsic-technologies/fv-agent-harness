import Kernel.Proofs.ProcessRingsTicks

set_option autoImplicit false
namespace Kernel.Proofs.Direct.ProcessRings
open X86.Machine Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView

variable {s : TraceStates} {k n N : Nat} {p : Rings.Pipe}

def RingSite (s : TraceStates) (t : Nat) : Prop :=
  (s t).cpu.CPL = 0 ∧
    ((s t).cpu.RIP = 0x2028a2 ∨ (s t).cpu.RIP = 0x2028b4 ∨ (s t).cpu.RIP = 0x20265b)

def Completed (s : TraceStates) (k : Nat) (p : Rings.Pipe) (j N : Nat) : Prop :=
  ∃ c, j < c ∧ (∀ u, j < u → u ≤ c → u ≤ N → ¬ RingSite s (k+u)) ∧
    (c ≤ N → ¬ Quiet s (k+c) p)

theorem closed_of_site
    (complete : ∀ j < n, HeadSite s (k+j) p → Completed s k p j n)
    (site : RingSite s (k+n)) : Closed s k p n := by
  intro j e o
  obtain ⟨c,lt,inner,close⟩ := complete j o.1 o.2.1
  by_cases before : c < n
  · exact close (Nat.le_of_lt before) (o.2.2.2 c lt before)
  · exact inner n o.1 (Nat.le_of_not_lt before) (Nat.le_refl n) site

end Kernel.Proofs.Direct.ProcessRings
