import Harness.Proofs.PipeReadPreflight
import Harness.Proofs.ScheduledPipeSeries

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
open Low (High Cell callee Called AtCall readTarget writeTarget)
variable {proc src dst ret sp high : Word}
open _root_.JobChannel.Harness.Isolation Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.PacketFilter
variable {wr : Bool}

variable {evt : Transfer} {answer : Word} {log : Tape}

structure Receipt (r : KernelRun) (k n t u : Nat) (root ret answer : Word)
    (d : Pipe) (evt : Transfer) : Prop where
  returned : Low.Restored r (k+n) (k+u) root ret answer
  next : Window r k u d
  main : ∃ l, n ≤ l ∧ l ≤ t ∧ Over r (k+n) (k+l) ∧ Segment r k l t evt
  after : Over r (k+(t+1)) (k+u)

theorem Over.refl (r : KernelRun) (k : Nat) : Over r k k :=
  ⟨Nat.le_refl _,fun _ a b => by omega,fun _ a b => by omega⟩

theorem Receipt.single (h : Receipt r k n t u root ret answer d evt)
    (o : Ordinary r) : Single r k n t u evt := by
  obtain ⟨l,_,le,left,step⟩ := h.main
  have hi := h.after.order
  have run := step.check o (h.next.frames.cut (by omega))
  exact Single.prepend (left.wait (h.next.frames.cut (by omega))) ⟨run,h.after.wait run.frames⟩

theorem Series.pad (a : Series r k log n) (span : Over r (k+n) (k+t))
    (rows : ∀ i, n ≤ i → i < t → log i = ⟨.idle,true⟩) : Series r k log t := by
  have le := span.order
  by_cases eq : n = t
  · exact eq ▸ a
  cases t with
  | zero => omega
  | succ i =>
    exact .step a (.stack (by omega) span) (fun j lo hi => rows j lo (by omega))
      (rows i (by omega) (by omega))

theorem Receipt.series (h : Receipt r k n t u root ret answer d evt)
    (a : Series r k log n)
    (rows : ∀ i, n ≤ i → i < u → log i = ⟨if i = t then evt else .idle,true⟩) :
    Series r k log u := by
  obtain ⟨l,lo,le,left,step⟩ := h.main
  have hi := h.after.order
  have before := a.pad left (by
    intro i p q
    rw [rows i p (by omega),ite_eq_right (by omega)])
  apply Series.pad (Series.step before step ?_ ?_) h.after
  · intro i p q
    rw [rows i (by omega) q,ite_eq_right (by omega)]
  · intro i p q
    rw [rows i (by omega) (by omega),ite_eq_right (by omega)]
  · rw [rows t (by omega) (by omega),ite_eq_left rfl]

theorem noTransfer (w : Window r k n d) (lo : n ≤ t)
    (done : Low.Quiet r (k+n) (k+(t+1)) root ret answer) :
    Receipt r k n t (t+1) root ret answer d .idle := by
  exact ⟨done.toRestored,w.over done.over,
    ⟨n,Nat.le_refl _,lo,Over.refl _ _,.stack lo done.over⟩,Over.refl _ _⟩

end JobChannel.HTTPS.Agent.Pipes
