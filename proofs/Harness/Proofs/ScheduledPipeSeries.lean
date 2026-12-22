import Harness.Proofs.UserSegment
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
variable {evt : Transfer} {passive : Bool}

inductive Segment (r : KernelRun) (k n : Nat) : Nat → Transfer → Prop where
  | user {i : Fin 16} (h : Device.User r (k+n) i) : Segment r k n n .idle
  | stack {t : Nat} (le : n ≤ t) (h : Over r (k+n) (k+(t+1))) : Segment r k n t .idle
  | buffer {t : Nat} {e : Transfer} (op : UserSegment r k n t e) : Segment r k n t e
  | write {d : Pipe} {root : Word} {len : Nat}
      (start : Frames r k n → WriteReady r k n root d len) :
      Segment r k n (n+6+7*len+1) (.send d (block r (k+n) len))
  | read {d : Pipe} {root : Word} {len u : Nat}
      (start : Frames r k n → ReadEntry r k n root d len)
      (copy : CopyGap r (k+(n+4+7*len)) (k+u) root) :
      Segment r k n (u+4) (.take d (block r (k+(n+4+7*len)) len))
  | staging {d : Pipe} {root : Word} {len t : Nat}
      (start : Frames r k n → ReadEntry r k n root d len)
      (lo : n ≤ t) (hi : t < n+4+7*len) : Segment r k n t .idle
  | earlier {t : Nat} {x : Transfer} {i : Nat} (seg : Segment r k n t x) (lo : n ≤ i) (lt : i < t) :
      Segment r k n i .idle

theorem Segment.check (h : Segment r k n t evt) (o : Ordinary r) (f : Frames r k n) :
    Occurs r k n t evt := by
  induction h with
  | user user =>
    have w := Waits.user f o.booted o.booted.confinement user
    exact w.stop (Nat.le_refl _) (Nat.lt_succ_self _)
  | stack le gap =>
    have w := gap.wait (k := k) (t := _+1) f
    exact w.stop le (Nat.lt_succ_self _)
  | buffer op => exact op.check o f
  | write start => exact ((start f).complete o).occurs
  | read start copy => exact (start f).occurs o copy
  | staging start lo hi => exact ((start f).staged o).prior.stop lo hi
  | earlier _ lo lt ih => exact ih.atCut lo lt

def Unrelated (r : KernelRun) (k : Nat) :=
  ∀ d, Stationary r k d ∨ (sampleAt r (k+1) d).allocated = false

theorem Unrelated.check (h : Unrelated r (k+n)) (ok : Frames r k n) :
    Frames r k (n+1) ∧ Changes r k n .idle := by
  constructor
  · apply ok.advance
    intro d
    rcases h d with same | off
    · exact (same.silent ok).keep
    · have bad : (slot r k (n+1) d).allocated ≠ true := by
        change (slot r k (n+1) d).allocated = false at off
        simp [off]
      exact ⟨fun _ live => absurd live bad,fun _ live => absurd live bad⟩
  · intro d
    rcases h d with same | off
    · exact ⟨(same.silent ok).write_eq,(same.silent ok).read_eq⟩
    · change (slot r k (n+1) d).allocated = false at off
      simp [written,increase,read,decrease,off,Transfer.out,Transfer.incoming]

variable {tape : Tape}

inductive Series (r : KernelRun) (k : Nat) (log : Tape) : Nat → Prop where
  | start : Series r k log 0
  | other {n : Nat} (prior : Series r k log n) (step : Unrelated r (k+n))
      (row : log n = ⟨.idle,false⟩) : Series r k log (n+1)
  | step {n t : Nat} {evt : Transfer} (prior : Series r k log n) (segment : Segment r k n t evt)
      (pad : ∀ i, n ≤ i → i < t → log i = ⟨.idle,true⟩)
      (commit : log t = ⟨evt,true⟩) : Series r k log (t+1)

theorem Series.check (h : Series r k tape n) (o : Ordinary r) (start : Open (r.state k).cpu.external) :
    Checked r k tape n := by
  induction h with
  | start => exact ⟨⟨start,fun _ lt => by omega⟩,fun _ lt => by omega,fun _ lt => by omega⟩
  | @other n prior step row ih =>
    obtain ⟨more,blank⟩ := step.check ih.frames
    refine ⟨more,?_,?_⟩
    · intro i hi
      by_cases e : i = n
      · subst i; rw [row]; exact blank
      exact ih.effect _ (by omega)
    · intro i hi flag
      by_cases e : i = n
      · subst i; simp [row] at flag
      exact ih.privateSteps _ (by omega) flag
  | @step n t evt prior seg pad commit ih =>
    have run := seg.check o ih.frames
    refine ⟨run.frames,?_,?_⟩
    · intro i hi
      by_cases lt : i < n
      · exact ih.effect _ lt
      by_cases e : i = t
      · subst i; rw [commit]; exact run.effect
      rw [pad i (by omega) (by omega)]
      exact (run.pending i (by omega) (by omega)).changes
    · intro i hi flag
      by_cases lt : i < n
      · exact ih.privateSteps _ lt flag
      exact run.quiet i (by omega) (by omega)

theorem Checked.cut (h : Checked r k tape n) (le : t ≤ n) :
    Checked r k tape t :=
  ⟨h.frames.cut le,fun i hi => h.effect i (Nat.lt_of_lt_of_le hi le),
   fun i hi => h.privateSteps i (Nat.lt_of_lt_of_le hi le)⟩

end JobChannel.HTTPS.Agent.Pipes
