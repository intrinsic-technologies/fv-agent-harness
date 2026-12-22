import Harness.Proofs.ControllerDispatchCycle

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Core
open Kernel.Spec Kernel.Spec.Layout Harness.Spec.Runtime
open _root_.JobChannel.Harness Controller Controller.Dispatch
open Pipes (Tape Checked coreBytes acquired issued)
open X86.Machine JobChannel.Startup
open JobChannel.Controller.Writing
open JobChannel.Startup.Virtual
open scoped JobChannel.Broker.Linked.Binary.Slot3
variable {r : KernelRun} {k n i j t l : Nat} {d e : Pipe} {log : Tape} {data more : Bytes}
open JobChannel.CoreTransfer JobChannel.Gate
open _root_.JobChannel.Harness.Isolation (Flow)
open Traffic.Atomic (Vacant state Good)
variable {input old raw unused : Bytes} {c c' : Traffic.Channel} {f : Flow} {peer : Nat}
  {s a z origin : CPU} {v : BitVec 64} {signals rest : List Signal} {back : Bool}
variable {p q : Ports} {net results : Bytes}

inductive Walk (log : Tape) (n : Nat) : Nat → CPU → List Signal → Prop where
  | done {i : Nat} {s : CPU} {rs : List Signal} (idle : Unobserved log i n) :
      Walk log n i s rs
  | step {i j : Nat} {s a z : CPU} {rs left : List Signal} {d : Pipe} {back : Bool}
      {data : Bytes} (go : Travel s a) (pc : a.RIP = pcAt 0xb00)
      (fd : dword a 7 = BitVec.ofNat 32 d.fd)
      (visit : Visit log a d i a rs j z left back data)
      (next : back = true → Walk log n j z left)
      (last : back = false → Unobserved log j n) : Walk log n i s rs

theorem Walk.bound (h : Walk log n i s signals) : i ≤ n := by
  induction h with
  | done idle => exact idle.1
  | @step _ _ _ _ _ _ _ _ back _ _ _ _ visit _ last ih =>
    apply Nat.le_trans visit.batch.order
    by_cases b : back = true
    · exact ih b
    · exact (last (Bool.eq_false_iff.mpr b)).1

theorem Walk.shadow (h : Walk log n i s signals) (ok : Checked r k log n)
    (start : p.schedule = signals) (same : Same r k i p)
    (ready : Queues p (Pipes.sent r k n .reply) (Pipes.sent r k n .result)) :
    ∃ last, Shadow r k n last i s p := by
  induction h generalizing p with
  | done idle => exact ⟨p,.finish (idle.matched ok (Nat.le_refl _) p)⟩
  | @step i j s a z rs left d back data go pc fd visit next last ih =>
    have le : j ≤ n := by
      cases eq : back with
      | true => exact (next eq).bound
      | false => exact (last eq).1
    rw [←start] at visit
    obtain ⟨q,moves,sched,steps,matchIO⟩ := visit.cycle fd ok le same ready
    cases eq : back with
    | true =>
      obtain ⟨endState,tail⟩ := ih eq sched (matchIO.advance same) steps
      exact ⟨endState,.call go pc moves matchIO (fun _ => tail) (fun f => by rw [eq] at f; contradiction)⟩
    | false =>
      exact ⟨q,.call go pc moves matchIO (fun t => by rw [eq] at t; contradiction)
        (fun _ => ⟨rfl,(last eq).matched ok (Nat.le_refl _) q⟩)⟩

def Replay (r : KernelRun) (k n : Nat) (ed : Edition) (prelude : Nat) (log : Tape) :=
  ∃ cpu schedule, Gate.Steps (start r k ed) cpu prelude ∧ Walk log n 0 cpu schedule

theorem Replay.project {ed : Edition} {prelude : Nat}
    (h : Replay r k n ed prelude log) (ok : Checked r k log n) :
    Projected r k n ed prelude := by
  obtain ⟨cpu,schedule,entry,walk⟩ := h
  obtain ⟨last,shadow⟩ := walk.shadow ok rfl (initial r k n schedule)
    (Queues.empty _ _ schedule)
  exact ⟨cpu,schedule,last,entry,shadow⟩

end JobChannel.HTTPS.Agent.Core
