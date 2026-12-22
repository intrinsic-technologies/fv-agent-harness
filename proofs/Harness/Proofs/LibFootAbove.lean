import Harness.Proofs.LibFieldsDestSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFoot
open X86.Machine (PhysicalMemory)
open Kernel.Spec.Guarantees.ProcessView (Call)
open _root_.Harness.Spec.Headline (serviceUser)
open _root_.Harness.Spec.Runtime (large)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Spec.ServiceSlot (Word)

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

def Above (r : KernelRun) (i l top : Nat) : Prop :=
  ∀ u, i ≤ u → u < l → serviceUser r u = true →
    (serviceUser r (u+1) = true → ∀ x : Word, top ≤ x.toNat →
      PhysicalMemory.read (slotCpu r (u+1)).external x =
        PhysicalMemory.read (slotCpu r u).external x) ∧
    (Call large r.state 0 u →
      LibFields.Destination (slotCpu r u) (fun q n => 0 < n → q.toNat + n ≤ top))

namespace Above
variable {r : KernelRun} {i j l a b top top' : Nat}

theorem nil : Above r i i top := by
  intro u iu ui
  exact (Nat.not_lt_of_ge iu ui).elim

theorem atStep
    (kept : serviceUser r i = true → serviceUser r (i+1) = true →
      ∀ x : Word, top ≤ x.toNat →
        PhysicalMemory.read (slotCpu r (i+1)).external x =
          PhysicalMemory.read (slotCpu r i).external x)
    (output : serviceUser r i = true → Call large r.state 0 i →
      LibFields.Destination (slotCpu r i) (fun q n => 0 < n → q.toNat + n ≤ top)) :
    Above r i (i+1) top := by
  intro u iu ui pre
  have eq := Nat.le_antisymm (Nat.le_of_lt_succ ui) iu
  subst u
  exact ⟨kept pre,output pre⟩

theorem one
    (kept : serviceUser r i = true → serviceUser r (i+1) = true →
      ∀ x : Word, top ≤ x.toNat →
        PhysicalMemory.read (slotCpu r (i+1)).external x =
          PhysicalMemory.read (slotCpu r i).external x)
    (quiet : serviceUser r i = true → ¬ Call large r.state 0 i) :
    Above r i (i+1) top :=
  atStep kept (fun pre call => (quiet pre call).elim)

theorem join (left : Above r i j top) (right : Above r j l top) : Above r i l top := by
  intro u iu ul
  exact if h : u < j then left u iu h else right u (Nat.le_of_not_gt h) ul

theorem mono (h : Above r i l top) (le : top ≤ top') : Above r i l top' := by
  intro u iu ul pre
  obtain ⟨kept,issue⟩ := h u iu ul pre
  refine ⟨fun post x bound => kept post x (Nat.le_trans le bound), ?_⟩
  intro call
  obtain ⟨read,clock,other⟩ := issue call
  exact ⟨fun op pos => Nat.le_trans (read op pos) le,
    fun op pos => Nat.le_trans (clock op pos) le,
    fun op pos => Nat.le_trans (other op pos) le⟩

theorem restrict (h : Above r i l top) (ia : i ≤ a) (bl : b ≤ l) :
    Above r a b top := by
  intro u au ub
  exact h u (Nat.le_trans ia au) (Nat.lt_of_lt_of_le ub bl)

end Above

end JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFoot
