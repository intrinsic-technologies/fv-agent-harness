import Kernel.Proofs.ProcessFilePoolOpenHeld

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessView.Files (generation Inode)
open RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k l t : Nat} {b a c d : PlatformState} {u : Inode}

def Gen (u : Inode) : Check := fun _ a c _ => generation c.cpu.external u = generation a.cpu.external u

omit [Kernel.Proofs.NetworkConfig] in
theorem sameGen (path : Span e sig (Gen u) k a l c) :
    generation c.cpu.external u = generation a.cpu.external u :=
  path.fold (fun _ z => generation z.cpu.external u = generation a.cpu.external u) rfl
    fun _ _ _ _ prev _ hit => Eq.trans hit prev

omit [Kernel.Proofs.NetworkConfig] in
theorem Held.here : Held e sig k a k a := by
  intro _ _ _ _
  exact .zero _ _

def Prior (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (a : PlatformState) : Resume.Post :=
  fun l c => Held e sig k a l c ∧ ∀ u, ProcessFilePool.Present a u → Span e sig (Gen u) k a l c

def Later (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (a : PlatformState) : Resume.Post :=
  fun l c => Held e sig k a l c ∧ ∀ u, ProcessFilePool.Present c u → Span e sig (Gen u) k a l c

def Both (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (a : PlatformState) : Resume.Post :=
  fun l c => Held e sig k a l c ∧ ∀ u, ProcessFilePool.Present a u → ProcessFilePool.Present c u → Span e sig (Gen u) k a l c

omit [Kernel.Proofs.NetworkConfig] in
theorem Prior.trans (first : Prior e sig k a l c) (last : Prior e sig l c t d) :
    Prior e sig k a t d := by
  refine ⟨Held.trans first.1 last.1,?_⟩
  intro v live
  have path := first.2 v live
  exact path.trans (last.2 v (live.later (sameGen path)))

omit [Kernel.Proofs.NetworkConfig] in
theorem Later.trans (first : Later e sig k a l c) (last : Later e sig l c t d) :
    Later e sig k a t d := by
  refine ⟨Held.trans first.1 last.1,?_⟩
  intro v live
  have path := last.2 v live
  exact (first.2 v (live.later (sameGen path).symm)).trans path

omit [Kernel.Proofs.NetworkConfig] in
theorem Prior.thenBoth (first : Prior e sig k a l c) (last : Both e sig l c t d) :
    Both e sig k a t d := by
  refine ⟨Held.trans first.1 last.1,?_⟩
  intro v live survivors
  have path := first.2 v live
  exact path.trans (last.2 v (live.later (sameGen path)) survivors)

def Step : Check := fun _ a _ _ => a.cpu.CPL = 0

def Tracked (e : PlatformEnv) (sig : SignalSchedule) (P : Check) (n i : Nat) (b : PlatformState)
    (R : Resume.Post) : Prop :=
  Resume.PlanCost e sig P n i b (fun j c => R j c ∧ Prior e sig i b j c)

namespace Tracked
variable {B : Check}

omit [Kernel.Proofs.NetworkConfig] in
theorem here {i : Nat} {b : PlatformState} {R : Resume.Post} (h : R i b) :
    Tracked e sig B 0 i b R :=
  Resume.PlanCost.here ⟨h,Held.here,fun _ _ => .zero _ _⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem weaken {i n : Nat} {b : PlatformState} {R S : Resume.Post}
    (path : Tracked e sig B n i b R) (f : ∀ {j c}, R j c → S j c) :
    Tracked e sig B n i b S :=
  Resume.PlanCost.weaken path fun ⟨h,frames⟩ => ⟨f h,frames⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem bindVariable {R S : Resume.Post} {i n : Nat} {x : PlatformState}
    (path : Tracked e sig B n i x R)
    (next : ∀ {j y}, R j y → ∃ m, Tracked e sig B m j y S) :
    ∃ m, Tracked e sig B (n+m) i x S := by
  refine RunGuardCold.Cost.bindVariable path ?_
  rintro j y ⟨out,before⟩
  obtain ⟨m,tail⟩ := next out
  exact ⟨m,Resume.PlanCost.weaken tail fun ⟨post,after⟩ => ⟨post,Prior.trans before after⟩⟩

end Tracked

theorem prepend {R : Resume.Post} (seg : SegEnd w e sig b k a l c)
    (h : ∃ cost, Tracked e sig Step cost l c (fun l' c' =>
      SegEnd w e sig b l c l' c' ∧ R l' c')) :
    ∃ cost, Tracked e sig Step cost l c (fun l' c' =>
      SegEnd w e sig b k a l' c' ∧ R l' c') := by
  obtain ⟨cost,plan⟩ := h
  exact ⟨cost,plan.weaken fun ⟨s,r⟩ => ⟨seg.trans s,r⟩⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
