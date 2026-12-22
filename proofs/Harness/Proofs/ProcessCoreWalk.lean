import Harness.Proofs.ProcessCoreHistoryVisit

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ProcessCore
open Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller JobChannel.Controller.Dispatch
open JobChannel.Gate JobChannel.CoreTransfer JobChannel.Controller.Writing
open _root_.JobChannel.Harness (Pipe)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)

variable {P : Prop} {r : KernelRun} {k n i j : Nat} {ed : Edition}
  {s t caller : CPU} {q : Ports} {x : BitVec 64} {off ret : Nat} {d : Pipe} {data : Bytes}

def Missing (r : KernelRun) (k n : Nat) (P : Prop) (s : CPU) (q : Ports) : Prop :=
  Core.Queues q (Pipes.sent r k n .reply) (Pipes.sent r k n .result) ∧
    ∃ i, Position r k n i s ∧ Core.Same r k i q ∧
      ∀ signals, Core.Walk (Pipes.processTape r k) n i s signals → P → False

theorem dispatch_of_contradiction (trace : Scheduled r k n)
    (close : ∀ {p q : CPU},
      Sending (Built.image ed) ed (Controller.owner ed) p q (Harness.prior []) (Dispatch.initialLeft (Controller.owner ed))
        (Dispatch.transcript (Controller.owner ed) []) →
      Missing r k n True q (Ports.initial (Pipes.sent r k n .reply) (Pipes.sent r k n .result) []) →
      False) : DispatchWalk r k n ed := by
  intro i p q idle z send
  apply Classical.byContradiction
  intro no
  have initial := Core.initial r k n []
  have quiet := idle.unobserved trace (.inl rfl) z.hi
  have ok := trace.view.checked trace.kernel trace.first
  exact close send ⟨Core.Queues.empty _ _ _,i,z,(quiet.matched ok z.hi _).advance initial,
    fun rs h _ => no ⟨rs,h⟩⟩

theorem Missing.after (h : Missing r k n P s q) (trace : Scheduled r k n)
    (finish : ReadsWrites r k n → P)
    (path : Travel s t) (execute : ∀ i, Position r k n i s → Reaches r k n i t) :
    Missing r k n P t q := by
  obtain ⟨queues,i,z,same,no⟩ := h
  have ok := trace.view.checked trace.kernel trace.first
  rcases execute i z with quiet | ⟨j,idle,next⟩
  · exact (no [] (.done (quiet.unobserved trace (.inr z.user) (Nat.le_refl n)))
      (finish (z.before.silent quiet))).elim
  have blank := idle.unobserved trace (.inr z.user) next.hi
  refine ⟨queues,j,next,(blank.matched ok next.hi _).advance same,?_⟩
  intro rs walk done
  refine no rs ?_ done
  cases earlier_walk blank walk with
  | done rest => exact .done rest
  | step go pc fd visit more last => exact .step (path.join go) pc fd visit more last

theorem Missing.cycle (h : Missing r k n P s q) (trace : Scheduled r k n)
    (visits : TransferVisitsWith r k n ed P)
    (inv : Invocation (Built.image ed) caller s off ret [] d x data)
    (sp : Window.Span Slot2.pages x.toNat data.length)
    (sep : d.writes = false → Virtual.Separate s x data.length)
    (dead : Compiled.incoming (pcAt ret) = 0) :
    ∃ rs t q', Cycle s {q with schedule := rs} t q' true ∧ Missing r k n P t q' := by
  obtain ⟨queues,i,z,same,no⟩ := h
  rcases visits z inv sp sep dead with blank | ⟨j,t,back,payload,_,hi,run,post⟩
  · exact (no [] (.done blank.1) blank.2).elim
  rcases post with ⟨cut,done⟩ | ⟨rfl,next⟩
  · subst j
    obtain ⟨rs,visit⟩ := run [] (fun _ => rfl)
    have empty : Core.Unobserved (Pipes.processTape r k) n n :=
      ⟨Nat.le_refl _,fun _ lo lt => (Nat.not_lt_of_ge lo lt).elim⟩
    exact (no _ (.step (.nil _) inv.enter.rip inv.args.fd visit
      (fun _ => .done empty) (fun _ => empty)) done).elim
  have absent : ∀ rs, Core.Walk (Pipes.processTape r k) n j t rs → P → False := by
    intro rs walk
    obtain ⟨used,visit⟩ := run rs (by simp)
    exact no _ (.step (.nil _) inv.enter.rip inv.args.fd visit
      (fun _ => walk) (by simp))
  obtain ⟨used,visit⟩ := run [] (fun _ => rfl)
  let p := {q with schedule := used ++ []}
  have previous : Core.Same r k i p := by
    intro e
    rw [← same e]
    cases e <;> rfl
  have input : Core.Queues p (Pipes.sent r k n .reply) (Pipes.sent r k n .result) :=
    ⟨queues.request,queues.reply,queues.command,queues.result⟩
  have ok := trace.view.checked trace.kernel trace.first
  obtain ⟨q',cycle,_,out,advance⟩ := visit.cycle (p := p) inv.args.fd ok hi previous input
  exact ⟨used ++ [],t,q',cycle,out,j,next,advance.advance previous,absent⟩

def Terminal (r : KernelRun) (k n : Nat) (ed : Edition) : Prop :=
  ∀ {i : Nat} {s : CPU}, Position r k n i s →
    Controller.Placed (Built.image ed) s 0x13 →
    Core.Unobserved (Pipes.processTape r k) i n ∧
      (Kernel.Spec.Guarantees.ProcessView.User r.state (k+n) 2 → ReadsWrites r k n)

structure Replay (r : KernelRun) (k n : Nat) (ed : Edition) (P : Prop) : Prop where
  trace : Scheduled r k n
  visits : TransferVisitsWith r k n ed P
  execute : ∀ {i : Nat} {s t : CPU}, Position r k n i s →
    Compiled.Step s t → Reaches r k n i t
  terminal : Terminal r k n ed
  finish : (Kernel.Spec.Guarantees.ProcessView.User r.state (k+n) 2 → ReadsWrites r k n) → P

theorem Replay.travel (run : Replay r k n ed P) (path : CheckedTravel s t)
    (p : Position r k n i s) : Reaches r k n i t := by
  induction path generalizing i with
  | nil => exact .inr ⟨i,⟨Nat.le_refl _,fun _ lo hi => False.elim (by omega)⟩,p⟩
  | cons _ step _ ih =>
    rcases run.execute p step with done | ⟨j,idle,z⟩
    · exact .inl done
    · exact (ih z).prepend idle

theorem Missing.travel (h : Missing r k n P s q) (run : Replay r k n ed P)
    (path : CheckedTravel s t) : Missing r k n P t q :=
  h.after run.trace (fun history => run.finish fun _ => history) path.forget fun _ z =>
    run.travel path z

theorem Missing.endAt {rc : BitVec 64} (h : Missing r k n P s q) (run : Replay r k n ed P)
    (exit : Exit (Built.image ed) s t rc) : False := by
  obtain ⟨_,_,z,_,no⟩ := h.travel run exit.path
  have last := run.terminal z exit.point
  exact no [] (.done last.1) (run.finish last.2)

end JobChannel.HTTPS.Agent.ProcessCore
