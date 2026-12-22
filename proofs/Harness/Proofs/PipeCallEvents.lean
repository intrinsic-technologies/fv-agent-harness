import Harness.Proofs.ScheduledPipeSeries
import Harness.Proofs.ReleasePolicy
import Harness.Spec.Agent.PipesTape
import Harness.Spec.Agent.Service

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

variable {tape : Tape}

theorem Checked.issued_eq (h : Checked r k tape n) (d : Pipe) :
    sent r k n d = issued tape n d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sent_next,ih (h.cut (Nat.le_succ _)),(h.effect n (Nat.lt_succ_self _) d).1]
    rfl

theorem Checked.acquired_eq (h : Checked r k tape n) (d : Pipe) :
    taken r k n d = acquired tape n d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [taken_next,ih (h.cut (Nat.le_succ _)),(h.effect n (Nat.lt_succ_self _) d).2]
    rfl

theorem Checked.core_eq (h : Checked r k tape n) (le : t ≤ n) (i : Nat) (d : Pipe) :
    Core.interval r k i t d = coreBytes tape i t d := by
  unfold Core.interval coreBytes
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j mem
  obtain ⟨l,hl,eq⟩ := List.mem_range'.mp mem
  have atStep := h.effect j (by omega) d
  unfold Core.delta Transfer.core
  rw [atStep.1,atStep.2]

end JobChannel.HTTPS.Agent.Pipes

namespace JobChannel.HTTPS.Agent
open Disclosure hiding sent
open Pipes (Tape Checked issued acquired)
open _root_.JobChannel.Harness
variable {r : KernelRun} {k n : Nat} {ed : Controller.Edition} {a : ClientTrace} {tape : Tape}

theorem ServiceSteps.client (s : ServiceSteps r k n ed a tape) (ok : Checked r k tape n) :
    Client r k n ed a := by
  refine ⟨s.entry,?_,?_⟩
  · intro i lt
    rw [(ok.cut (Nat.le_of_lt lt)).acquired_eq]
    exact s.action i lt
  · intro i lt
    rw [(ok.cut (Nat.le_of_lt lt)).issued_eq,(ok.effect i lt .reply).1]
    cases e : (tape i).event with
    | idle | take => exact List.nil_prefix
    | send d b =>
      by_cases eq : d = .reply
      · subst d
        simpa only [Pipes.Transfer.out,↓reduceIte] using s.source i lt b e
      · rw [Pipes.Transfer.out,ite_eq_right eq]
        exact List.nil_prefix

end JobChannel.HTTPS.Agent
