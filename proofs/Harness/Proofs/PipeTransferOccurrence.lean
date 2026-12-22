import Harness.Proofs.ReadJoin
import Harness.Spec.Agent.PipesTape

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

variable {evt : Transfer}

theorem Idle.changes (h : Idle r k n) : Changes r k n .idle :=
  fun d => ⟨(h d).write_eq,(h d).read_eq⟩

theorem Change.outgoing (h : Change r k n d data []) :
    Changes r k n (.send d data) := by
  intro e
  by_cases ne : d = e
  · subst e
    simpa only [Transfer.out,Transfer.incoming,↓reduceIte] using And.intro h.write_eq h.read_eq
  · have rest := h.other e ne
    simpa only [Transfer.out,Transfer.incoming,ite_eq_right ne] using
      And.intro rest.write_eq rest.read_eq

theorem Change.incoming (h : Change r k n d [] data) :
    Changes r k n (.take d data) := by
  intro e
  by_cases ne : d = e
  · subst e
    simpa only [Transfer.out,Transfer.incoming,↓reduceIte] using And.intro h.write_eq h.read_eq
  · have rest := h.other e ne
    simpa only [Transfer.out,Transfer.incoming,ite_eq_right ne] using
      And.intro rest.write_eq rest.read_eq

structure Occurs (r : KernelRun) (k n t : Nat) (evt : Transfer) : Prop where
  order : n ≤ t
  frames : Frames r k (t+1)
  pending : ∀ i, n ≤ i → i < t → Idle r k i
  effect : Changes r k t evt
  quiet : ∀ i, n ≤ i → i ≤ t → Low.NoIssue r (k+i)

theorem Waits.stop (w : Waits r k n t) (lo : n ≤ i) (lt : i < t) :
    Occurs r k n i .idle :=
  ⟨lo,w.frames.cut lt,fun j a b => w.idle j a (Nat.lt_trans b lt),
   (w.idle i lo lt).changes,fun j a b => w.quiet j a (Nat.lt_of_le_of_lt b lt)⟩

theorem Occurs.atCut (h : Occurs r k n t evt) (lo : n ≤ i) (lt : i < t) :
    Occurs r k n i .idle :=
  ⟨lo,h.frames.cut (by omega),fun j a b => h.pending j a (Nat.lt_trans b lt),
   (h.pending i lo lt).changes,fun j a b => h.quiet j a (by omega)⟩

theorem Occurs.ofEnd (w : Waits r k n t) (frames : Frames r k (t+1))
    (effect : Changes r k t evt) (quiet : Low.NoIssue r (k+t)) :
    Occurs r k n t evt := by
  refine ⟨w.order,frames,w.idle,effect,?_⟩
  intro i lo hi
  by_cases eq : i = t
  · subst i; exact quiet
  exact w.quiet i lo (by omega)

theorem Published.occurs (p : Published r k n t root d len) :
    Occurs r k n t (.send d (block r (k+n) len)) :=
  Occurs.ofEnd p.prior p.gain.frames p.gain.outgoing p.quiet

theorem ReadEntry.occurs (s : ReadEntry r k n root d len) (o : Ordinary r)
    (gap : CopyGap r (k+(n+4+7*len)) (k+u) root) :
    Occurs r k n (u+4) (.take d (block r (k+(n+4+7*len)) len)) := by
  obtain ⟨read,bytes⟩ := s.complete o gap
  have eq := read.loss.incoming
  rw [← read.loss.read_eq,bytes] at eq
  exact Occurs.ofEnd read.prior read.loss.frames eq read.quiet

end JobChannel.HTTPS.Agent.Pipes
