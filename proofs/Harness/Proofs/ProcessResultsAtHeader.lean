import Harness.Proofs.ProcessResultsSession
import Harness.Proofs.ProcessResultsSample
import Harness.Proofs.ProcessResultsInvoke

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Kernel.Spec.Guarantees.ProcessView (Call Attribution nr)
open ResultIO (Grounded reply)

variable {r : KernelRun} {k n j l target i : Nat} {who : Attribution}
  {s t main : CPU} {f : Frame} {a : Tools.Action} {bytes : Bytes} {es : List ResultIO.Event}
  {rows : List (Frame × ResultIO.Observation)} {o : ResultIO.Observation}

theorem Answer.later (h : Answer r k j i f es o) (lt : j ≤ l)
    (same : Pipes.taken r k (l-k) .command = Pipes.taken r k (j-k) .command) :
    Answer r k l i f es o := by
  unfold Answer at h ⊢
  cases eq : Tools.prepare f with
  | none => rw [eq] at h; exact h
  | some action =>
    rw [eq] at h
    exact ⟨ProcessTools.accepted_later h.1 lt same,h.2⟩

structure AtWrite (r : KernelRun) (k target : Nat) (rows : List (Frame × ResultIO.Observation))
    (f : Frame) (o : ResultIO.Observation) (main : CPU) (j : Nat) (s : CPU) : Prop where
  commands : rows.map Prod.fst ++ [f] = ToolIO.frames r k (j-k)
  observed : ∃ es, Before r k target rows.length f (answers reply rows) es j s ∧
    Answer r k j rows.length f es o
  call : Call large r.state 1 j
  header : HeaderTrap s (reply f o)
  descriptor : Descriptor s
  sp : stackPtr s = stackPtr main
  bp : gpr s 5 = gpr main 5
  flag : gpr s 14 = 1

theorem Before.header (h : Before r k target rows.length f (answers reply rows) es j s)
    (v : Visits r k n target who) (commands : rows.map Prod.fst ++ [f] = ToolIO.frames r k (j-k))
    (answer : Answer r k j rows.length f es o) (trap : HeaderTrap s (reply f o))
    (descriptor : Descriptor s) (sp : stackPtr s = stackPtr main)
    (bp : gpr s 5 = gpr main 5) (flag : gpr s 14 = 1) :
    ∃ m, j ≤ m ∧ AtWrite r k target rows f o main m s := by
  obtain ⟨m,le,state,call⟩ := h.trap v (pc := 0x25d) (by decide) descriptor.image trap.issue.site.rip
  have same := (same_command h.past.current state.past.current le).symm
  refine ⟨m,le,?_,⟨es,state,answer.later le same⟩,call,trap,descriptor,sp,bp,flag⟩
  rw [commands,ToolIO.frames,ToolIO.frames,same]

theorem AtWrite.offer (h : AtWrite r k target rows f o main j s)
    (previous : Sources (Grounded r k n) rows)
    (published : Published r k n j) (later : ResultIO.AfterHeader r k n j rows.length f) :
    nr r.state j = 1 ∧ Offer r k j reply (Grounded r k n) rows f o [] (reply f o).header := by
  obtain ⟨es,state,answer⟩ := h.observed
  exact h.header.offer h.commands previous state.sent state.past answer h.call state.active.toSample
    published later

end JobChannel.HTTPS.Agent.ProcessResults
