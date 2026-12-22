import Harness.Proofs.ControllerAuxiliaryRings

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
open JobChannel.CoreTransfer JobChannel.Gate X86Proofs
open _root_.JobChannel.Harness.Isolation (Flow)
open Traffic.Atomic (Vacant state Good)
variable {input old raw unused : Bytes} {c c' : Traffic.Channel} {f : Flow} {peer : Nat}
  {s a z origin : CPU} {v : BitVec 64} {signals rest : List Signal} {back : Bool}

inductive Return (d : Pipe) (s a : CPU) (v : BitVec 64) (data : Bytes) : Prop where
  | send (dir : d.writes = true) (back : Outbox.WriteBack d s a v)
      (offer : Offer d s v data) : Return d s a v data
  | take (dir : d.writes = false) (back : Inbox.ReadBack d s a v data)
      (accept : Accept d s data) : Return d s a v data

inductive Visit (log : Tape) (origin : CPU) (d : Pipe) :
    Nat → CPU → List Signal → Nat → CPU → List Signal → Bool → Bytes → Prop where
  | cpu {s a z : CPU} {rs left : List Signal} {i j : Nat} {back : Bool} {data : Bytes}
      (user : ¬ TrapPc s.RIP) (before : s.RIP ≠ stackTop origin)
      (step : stepTo s a) (more : Visit log origin d i a rs j z left back data) :
      Visit log origin d i s rs j z left back data
  | ret {s : CPU} {rs : List Signal} {i j : Nat} (pc : s.RIP = stackTop origin)
      (blank : Unobserved log i j) : Visit log origin d i s rs j s rs true []
  | wait {s : CPU} {i j : Nat} (pc : TrapPc s.RIP) (blank : Unobserved log i j) :
      Visit log origin d i s [] j s [] false []
  | park {s z : CPU} {rs left : List Signal} {i j t : Nat} {back : Bool} {data : Bytes}
      (atCall : TrapPc s.RIP) (quiet : Unobserved log i t)
      (more : Visit log origin d t s rs j z left back data) :
      Visit log origin d i s (.park :: rs) j z left back data
  | reply {s a z : CPU} {v : BitVec 64} {rs left : List Signal}
      {i j t : Nat} {back : Bool} {b data : Bytes} (atCall : TrapPc s.RIP)
      (kernel : Return d s a v b) (commit : Contact log i t d b)
      (more : Visit log origin d t a rs j z left back data) :
      Visit log origin d i s (.reply v :: rs) j z left back (b ++ data)

theorem Visit.batch (h : Visit log origin d i s signals j z rest back data) :
    Batch log i j d data := by
  induction h with
  | cpu _ _ _ _ ih => exact ih
  | ret _ b | wait _ b => exact b.batch _
  | park _ gap _ ih => exact (gap.batch _).trans ih
  | reply _ _ x _ ih => exact x.batch.trans ih

theorem Visit.flush (h : Visit log origin d i s signals j z rest back data)
    (lane : Outbox.Lane d f peer) (prepared : Sender f c old) :
    ∃ out, Outbox.Flush origin d f s signals z rest back c out ∧
      Sender f out (old ++ data) := by
  induction h generalizing c old with
  | cpu user pc step _ ih =>
    obtain ⟨out,run,post⟩ := ih prepared
    exact ⟨out,.cpu user pc step run,post⟩
  | ret pc _ => rw [List.append_nil]; exact ⟨c,.ret pc,prepared⟩
  | wait pc _ => rw [List.append_nil]; exact ⟨c,.wait pc,prepared⟩
  | park atCall _ _ ih =>
    obtain ⟨out,run,post⟩ := ih prepared
    exact ⟨out,.park atCall run,post⟩
  | reply atCall kernel _ _ ih =>
    cases kernel with
    | take dir => rw [lane.writes] at dir; contradiction
    | send _ back offer =>
      obtain ⟨mid,evt,ready⟩ := offer.send lane prepared
      obtain ⟨out,run,post⟩ := ih ready
      rw [List.append_assoc] at post
      exact ⟨out,.reply atCall back evt run,post⟩

theorem Visit.pull (h : Visit log origin d i s signals j z rest back data)
    (lane : Inbox.Lane d f peer) (prepared : Receiver c (data ++ unused) old) :
    ∃ out, Inbox.Pull origin d f s signals z rest back c out ∧
      Receiver out unused (old ++ data) := by
  have reads : d.writes = false := by cases lane <;> rfl
  induction h generalizing c old with
  | cpu user pc step _ ih =>
    obtain ⟨out,run,post⟩ := ih prepared
    exact ⟨out,.cpu user pc step run,post⟩
  | ret pc _ =>
    rw [List.nil_append] at prepared
    rw [List.append_nil]
    exact ⟨c,.ret pc,prepared⟩
  | wait pc _ =>
    rw [List.nil_append] at prepared
    rw [List.append_nil]
    exact ⟨c,.wait pc,prepared⟩
  | park atCall _ _ ih =>
    obtain ⟨out,run,post⟩ := ih prepared
    exact ⟨out,.park atCall run,post⟩
  | reply atCall kernel _ _ ih =>
    cases kernel with
    | send dir => rw [reads] at dir; contradiction
    | take _ back accept =>
      rw [List.append_assoc] at prepared
      obtain ⟨mid,evt,ready⟩ := accept.take lane prepared
      obtain ⟨out,run,post⟩ := ih ready
      rw [List.append_assoc] at post
      exact ⟨out,.reply atCall back evt run,post⟩

end JobChannel.HTTPS.Agent.Core
