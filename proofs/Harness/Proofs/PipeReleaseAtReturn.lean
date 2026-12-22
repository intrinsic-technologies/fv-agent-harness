import Harness.Proofs.PipeReturnPaths
import Harness.Proofs.UserSegment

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

variable {entry pre : Nat} {answer : Word} {evt : Transfer}
open Low (Returning Unwound)

structure Done (r : KernelRun) (entry k n t : Nat) (root ret answer : Word) (d : Pipe) : Prop where
  unwind : Unwound r entry (k+n) (k+t) root ret answer
  wait : Waits r k n t
  next : Window r k t d

theorem returned (u : Unwound r entry (k+n) (k+t) root ret answer)
    (w : Window r k n d) : Done r entry k n t root ret answer d :=
  ⟨u,.plain w.frames u.steps,w.over (.plain u.steps)⟩

theorem ReadCallOK.finish (h : ReadCallOK r k n t root d high len)
    (stack : Returning r entry (k+n) false ret) (o : Ordinary r) :
    Done r entry k (t+1) (t+12) root ret (num len) d ∧
      HoldsBytes (r.state (k+(t+12))).cpu.external high ((current r k n d).peek len) := by
  have live := stack.keep h.frame (by intro eq; cases eq)
  have z := live.readSuccess o h.event.dest
  rw [h.event.count] at z
  exact ⟨returned z h.event.next,h.copied.move z.steps.high.ram⟩

theorem WriteCallOK.finish (h : WriteCallOK r k n t root d high len)
    (stack : Returning r entry (k+n) true ret) (o : Ordinary r) :
    Done r entry k (t+1) (t+6) root ret (num len) d := by
  have live := stack.keep h.frame (fun _ => h.preserved)
  have z := live.writeSuccess o h.dest
  rw [h.count] at z
  exact returned z h.next

theorem CopyFault.readExit (h : CopyFault r k n t root 0x202686 d)
    (stack : Returning r entry (k+n) false ret) (o : Ordinary r) :
    Done r entry k t (t+8) root ret 0xfffffffffffffff2 d ∧ Waits r k n (t+8) := by
  have live := stack.keep h.frame (by intro eq; cases eq)
  have z := live.read o h.dest
  rw [h.status] at z
  exact ⟨returned z h.next,h.wait.trans (.plain h.wait.frames z.steps)⟩

theorem WriteFault.finish (h : WriteFault r k n t root d)
    (stack : Returning r entry (k+n) true ret) (o : Ordinary r) :
    Done r entry k t (t+4) root ret 0xfffffffffffffff2 d ∧ Waits r k n (t+4) := by
  have live := stack.keep h.frame (fun _ => h.preserved)
  have z := live.write o h.dest
  rw [h.status] at z
  exact ⟨returned z h.next,h.wait.trans (.plain h.wait.frames z.steps)⟩

structure Single (r : KernelRun) (k n t u : Nat) (evt : Transfer) : Prop where
  event : Occurs r k n t evt
  tail : Waits r k (t+1) u

theorem Single.changes (h : Single r k n t u evt) (lo : n ≤ i) (hi : i < u) :
    Changes r k i (if i = t then evt else .idle) := by
  by_cases eq : i = t
  · subst i; rw [ite_eq_left rfl]; exact h.event.effect
  rw [ite_eq_right eq]
  by_cases lt : i < t
  · exact (h.event.pending i lo lt).changes
  exact (h.tail.idle i (by omega) hi).changes

theorem Single.quiet (h : Single r k n t u evt) (lo : n ≤ i) (hi : i < u) :
    Low.NoIssue r (k+i) := by
  by_cases le : i ≤ t
  · exact h.event.quiet i lo le
  exact h.tail.quiet i (by omega) hi

theorem Single.prepend (before : Waits r k pre n) (h : Single r k n t u evt) :
    Single r k pre t u evt := by
  have prior : Waits r k n t :=
    ⟨h.event.order,h.event.frames.cut (Nat.le_succ t),h.event.pending,
      fun i lo hi => h.event.quiet i lo (Nat.le_of_lt hi)⟩
  exact ⟨.ofEnd (before.trans prior) h.event.frames h.event.effect
    (h.event.quiet t h.event.order (Nat.le_refl _)),h.tail⟩

end JobChannel.HTTPS.Agent.Pipes
