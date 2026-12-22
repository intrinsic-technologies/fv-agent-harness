import Harness.Proofs.PipeCallEvents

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

def Unobserved (log : Tape) (i j : Nat) :=
  i ≤ j ∧ ∀ t, i ≤ t → t < j → ∀ d, (log t).event.core d = []

def packet (d : Pipe) (b : Bytes) : Pipes.Transfer :=
  if d.writes then .send d b else .take d b

theorem packet.core (d e : Pipe) (b : Bytes) :
    (packet d b).core e = if d = e then b else [] := by
  cases d <;> cases e <;> simp [packet,Pipe.writes,Pipes.Transfer.core,
    Pipes.Transfer.out,Pipes.Transfer.incoming]

inductive Contact (log : Tape) (i j : Nat) (d : Pipe) : Bytes → Prop where
  | none (blank : Unobserved log i j) : Contact log i j d []
  | one {t : Nat} {b : Bytes} (prior : Unobserved log i t)
      (same : (log t).event = packet d b) (later : Unobserved log (t+1) j) :
      Contact log i j d b

structure Batch (log : Tape) (i j : Nat) (d : Pipe) (data : Bytes) : Prop where
  order : i ≤ j
  active : coreBytes log i j d = data
  rest : ∀ e, d ≠ e → coreBytes log i j e = []

theorem coreAppend (a : i ≤ j) (b : j ≤ t) (log : Tape) (d : Pipe) :
    coreBytes log i t d = coreBytes log i j d ++ coreBytes log j t d := by
  have split : List.range' i (t-i) = List.range' i (j-i) ++ List.range' j (t-j) := by
    rw [show t-i = j-i + (t-j) by omega,←List.range'_append_1,Nat.add_sub_of_le a]
  rw [coreBytes,coreBytes,coreBytes,split,List.flatMap_append]

theorem Unobserved.empty (b : Unobserved log i j) (d : Pipe) :
    coreBytes log i j d = [] := by
  unfold coreBytes
  apply List.flatMap_eq_nil_iff.mpr
  intro t mem
  obtain ⟨u,lt,eq⟩ := List.mem_range'.mp mem
  apply b.2 t <;> omega

theorem Unobserved.batch (b : Unobserved log i j) (d : Pipe) : Batch log i j d [] :=
  ⟨b.1,b.empty d,fun e _ => b.empty e⟩

theorem Contact.batch (h : Contact log i j d data) : Batch log i j d data := by
  cases h with
  | none b => exact b.batch _
  | @one t b left same right =>
    have atTime (e : Pipe) : coreBytes log i j e = if d = e then data else [] := by
      rw [coreAppend left.1 (Nat.le_trans (Nat.le_succ _) right.1),left.empty,
        coreAppend (Nat.le_succ _) right.1,right.empty,List.nil_append,List.append_nil]
      simp only [coreBytes,show t.succ - t = 1 by omega,List.range'_one,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,same,packet.core]
    exact ⟨Nat.le_trans left.1 (Nat.le_trans (Nat.le_succ _) right.1),
      by rw [atTime,ite_eq_left rfl],fun e ne => by rw [atTime,ite_eq_right ne]⟩

theorem Batch.trans (a : Batch log i j d data) (b : Batch log j t d more) :
    Batch log i t d (data ++ more) := by
  refine ⟨Nat.le_trans a.order b.order,?_,?_⟩
  · rw [coreAppend a.order b.order,a.active,b.active]
  · intro e ne
    rw [coreAppend a.order b.order,a.rest _ ne,b.rest _ ne,List.append_nil]

end JobChannel.HTTPS.Agent.Core
