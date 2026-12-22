import Harness.Proofs.PipeLoopStorage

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

structure Waits (r : KernelRun) (k n l : Nat) : Prop where
  order : n ≤ l
  frames : Frames r k l
  idle : ∀ t, n ≤ t → t < l → Idle r k t
  quiet : ∀ t, n ≤ t → t < l → Low.NoIssue r (k+t)

theorem Waits.refl (h : Frames r k n) : Waits r k n n :=
  ⟨Nat.le_refl n,h,fun _ _ _ => by omega,fun _ _ _ => by omega⟩

theorem Waits.trans (a : Waits r k n l) (b : Waits r k l u) : Waits r k n u := by
  refine ⟨Nat.le_trans a.order b.order,b.frames,?_,?_⟩
  · intro j lo hi
    by_cases lt : j < l
    · exact a.idle j lo lt
    exact b.idle j (by omega) hi
  · intro j lo hi
    by_cases lt : j < l
    · exact a.quiet j lo lt
    exact b.quiet j (by omega) hi

theorem Waits.add (a : Waits r k n l) (h : Idle r k l) (quiet : Low.NoIssue r (k+l)) :
    Waits r k n (l+1) := by
  apply a.trans
  refine ⟨Nat.le_succ _,h.advance a.frames,?_,?_⟩
  · intro t lo hi
    have eq : t = l := by omega
    subst t; exact h
  · intro t lo hi
    have eq : t = l := by omega
    subst t; exact quiet

theorem Waits.same (h : Waits r k n l) (d : Pipe) :
    record r k l d = record r k n d := by
  have walk (i : Nat) (lo : n ≤ i) (hi : i ≤ l) :
      record r k i d = record r k n d := by
    induction lo with
    | refl => rfl
    | @step j le ih => exact (h.idle j le hi d).record_eq.trans (ih (by omega))
  exact walk l h.order (Nat.le_refl _)

theorem Waits.index_eq (h : Waits r k n l) (d : Pipe) (i : Nat) :
    (current r k l d).index i = (current r k n d).index i := by
  unfold current Journal.view Ring.index
  rw [h.same]

theorem Below.still (eq : Below (r.state (k+1)).cpu.external (r.state k).cpu.external) :
    ∀ d, Stationary r k d :=
  Stays.all (fun x lo => eq x (by omega))

theorem Below.used (eq : Below m' m) (d : Pipe) :
    (sample m' d).buffer.used = (sample m d).buffer.used := by
  have bd := baseLow d
  have count := countVal d
  exact congrArg UInt32.toNat (eq.word (a := base d+16) (by omega))

theorem Below.head (eq : Below m' m) (d : Pipe) :
    (sample m' d).buffer.head = (sample m d).buffer.head := by
  have bd := baseLow d
  have head := headVal d
  exact congrArg UInt32.toNat (eq.word (a := base d+12) (by omega))

theorem Below.cell (eq : Below m' m) (d : Pipe) (hi : i < chunkMax) :
    (sample m' d).buffer.atIndex i = (sample m d).buffer.atIndex i := by
  have bd := baseLow d
  have addr := cellVal d hi
  unfold chunkMax at hi
  exact eq.byte (a := Pipes.cell d i) (by omega)

theorem Below.scratch (eq : Below m' m) (hi : i < chunkMax) :
    ramReadByte m' (scratch i) = ramReadByte m (scratch i) := by
  have addr := scratchVal hi
  unfold chunkMax at hi
  exact eq.byte (by omega)

theorem Waits.plain (h : Frames r k n) (range : Low.Still r (k+n) (k+l)) :
    Waits r k n l := by
  have le : n ≤ l := Nat.le_of_add_le_add_left range.order
  have walk (i : Nat) (lo : n ≤ i) (hi : i ≤ l) : Waits r k n i := by
    induction lo with
    | refl => exact .refl h
    | @step j le ih =>
      have a := ih (by omega)
      have eq := range.below (k+j) (Nat.add_le_add_left a.order k) (by omega)
      exact a.add (.of_all a.frames eq.still) (range.quiet _ (Nat.add_le_add_left a.order k) (by omega))
  exact walk l le (Nat.le_refl _)

end JobChannel.HTTPS.Agent.Pipes
