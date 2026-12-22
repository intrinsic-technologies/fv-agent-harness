import Harness.Proofs.PipeReadSetup

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Pipes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout X86Proofs
open _root_.JobChannel.Harness Harness.Spec.Runtime
open Low (Word)
variable {d e : Pipe} {j : Journal} {r : KernelRun} {k n i t : Nat} {m m' : Ram}
  {p a x : Word} {v : BitVec n}
open Low (stage Reached reg lo num stride Ordinary)
variable {root q : Word} {l u : Nat} {b : UInt8} {data : Bytes}
variable {len : Nat}

def Static (m' m : Ram) :=
  ∀ x : Word, x.toNat < 0x1200000 → m'[x]? = m[x]?

theorem Static.byte (h : Static m' m) (lt : x.toNat < 0x1200000) :
    ramReadByte m' x = ramReadByte m x := congrArg (fun o : Option UInt8 => o.getD 0) (h _ lt)

theorem Static.word (h : Static m' m) (lt : x.toNat + 4 ≤ 0x1200000) :
    ramReadU32 m' x = ramReadU32 m x := by
  apply word_congr
  intro i hi
  apply h.byte
  rw [small_add (by omega)]
  omega

theorem Static.area (h : Static m' m) (support : Area m d) : Area m' d := by
  intro p hp
  have bd := baseLow d
  have low : p.toNat < 0x1200000 := by
    unfold Region chunkMax at hp
    omega
  rw [h p low]
  exact support p hp

theorem Static.head (h : Static m' m) (d : Pipe) :
    (sample m' d).buffer.head = (sample m d).buffer.head := by
  have bd := baseLow d
  have head := headVal d
  exact congrArg UInt32.toNat (h.word (x := base d+12) (by omega))

theorem Static.used (h : Static m' m) (d : Pipe) :
    (sample m' d).buffer.used = (sample m d).buffer.used := by
  have bd := baseLow d
  have count := countVal d
  exact congrArg UInt32.toNat (h.word (x := base d+16) (by omega))

theorem Static.cell (h : Static m' m) (d : Pipe) (hi : i < chunkMax) :
    (sample m' d).buffer.atIndex i = (sample m d).buffer.atIndex i := by
  have bd := baseLow d
  have addr := cellVal d hi
  unfold chunkMax at hi
  exact h.byte (x := Pipes.cell d i) (by omega)

structure Over (r : KernelRun) (l u : Nat) : Prop where
  order : l ≤ u
  static : ∀ t, l ≤ t → t < u → Static (r.state (t+1)).cpu.external (r.state t).cpu.external
  quiet : ∀ t, l ≤ t → t < u → Low.NoIssue r t

theorem Over.trans (a : Over r l t) (b : Over r t u) : Over r l u := by
  refine ⟨Nat.le_trans a.order b.order,?_,?_⟩
  · intro j lo hi
    by_cases lt : j < t
    · exact a.static j lo lt
    exact b.static j (by omega) hi
  · intro j lo hi
    by_cases lt : j < t
    · exact a.quiet j lo lt
    exact b.quiet j (by omega) hi

theorem Over.single (s : Static (r.state (k+1)).cpu.external (r.state k).cpu.external)
    (quiet : Low.NoIssue r k) : Over r k (k+1) := by
  refine ⟨by omega,?_,?_⟩
  · intro i lo hi
    have eq : i = k := by omega
    subst i; exact s
  · intro i lo hi
    have eq : i = k := by omega
    subst i; exact quiet

theorem Over.plain (s : Low.Still r l u) : Over r l u :=
  ⟨s.order,fun i lo hi x hx => s.below i lo hi x (by omega),s.quiet⟩

theorem Over.frame (h : Over r l u) :
    Static (r.state u).cpu.external (r.state l).cpu.external := by
  have walk : ∀ i, l ≤ i → i ≤ u →
      Static (r.state i).cpu.external (r.state l).cpu.external := by
    intro t start
    induction start with
    | refl => exact fun _ _ _ => rfl
    | @step j lo ih =>
      intro hi x lt
      exact (h.static j lo hi x lt).trans (ih (by omega) x lt)
  exact walk u h.order (Nat.le_refl _)

theorem Over.wait (h : Over r (k+n) (k+t)) (ok : Frames r k n) :
    Waits r k n t := by
  have walk (i : Nat) (lo : n ≤ i) (hi : i ≤ t) : Waits r k n i := by
    induction lo with
    | refl => exact .refl ok
    | @step j le ih =>
      have a := ih (by omega)
      have eq := h.static (k+j) (Nat.add_le_add_left a.order k) (by omega)
      have stay : Stays r (k+j) := fun x hx => eq x (by omega)
      exact a.add (.of_all a.frames stay.all) (h.quiet _ (Nat.add_le_add_left a.order k) (by omega))
  exact walk t (Nat.le_of_add_le_add_left h.order) (Nat.le_refl _)

theorem Window.over (w : Window r k n d) (gap : Over r (k+n) (k+t)) :
    Window r k t d := by
  have wait := gap.wait w.frames
  exact ⟨wait.frames,wait.live w.live,w.sync.move wait (gap.frame.head d),gap.frame.area w.area⟩

end JobChannel.HTTPS.Agent.Pipes
