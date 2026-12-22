import Harness.Proofs.ControllerTransferVisits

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

def Supply (c : Traffic.Channel) (full : Bytes) :=
  ∃ tail, Receiver c tail c.received ∧ c.received ++ tail = full

theorem Supply.empty (net : Bytes) : Supply (Traffic.start net) net :=
  ⟨net,Receiver.empty net,rfl⟩

structure Queues (p : Ports) (net results : Bytes) : Prop where
  request : Sender .request p.request (produced p.request)
  reply : Supply p.reply net
  command : Sender .command p.command (produced p.command)
  result : Supply p.result results

theorem Queues.empty (net results : Bytes) (rs : List Signal) :
    Queues (Ports.initial net results rs) net results :=
  ⟨Sender.empty _,Supply.empty net,Sender.empty _,Supply.empty results⟩

theorem Visit.write (h : Visit log origin d i s signals j z rest back data)
    (lane : Outbox.Lane d f peer) (prepared : Sender f c (produced c)) :
    ∃ out, Outbox.Flush origin d f s signals z rest back c out ∧
      Sender f out (produced out) ∧ produced out = produced c ++ data := by
  obtain ⟨out,run,post⟩ := h.flush lane prepared
  exact ⟨out,run,by rw [post.total]; exact post,post.total⟩

theorem Visit.read (h : Visit log origin d i s signals j z rest back data)
    (lane : Inbox.Lane d f peer) (prepared : Supply c input)
    (available : c.received ++ data <+: input) :
    ∃ out, Inbox.Pull origin d f s signals z rest back c out ∧
      Supply out input ∧ out.received = c.received ++ data := by
  obtain ⟨tail,pre,all⟩ := prepared
  obtain ⟨suffix,eq⟩ := available
  have split : tail = data ++ suffix := List.append_cancel_left (as := c.received)
    (by rw [all,←List.append_assoc,eq])
  rw [split] at pre
  obtain ⟨out,run,post⟩ := h.pull lane pre
  refine ⟨out,run,⟨suffix,?_,?_⟩,post.total⟩
  · rw [post.total]; exact post
  · rw [post.total,eq]

theorem Batch.available (h : Batch log i j d data) (ok : Checked r k log n) (le : j ≤ n)
    (dir : d.writes = false) (same : Same r k i p) :
    output p d ++ data <+: Pipes.sent r k n d := by
  have input := (ok.cut le).frames.account d
  have grow := split h.order r k d
  rw [stream,stream,dir,ite_eq_right (by decide),ite_eq_right (by decide),ok.core_eq le,h.active] at grow
  rw [same,stream,dir,ite_eq_right (by decide),←grow]
  exact input.2.1.trans (Pipes.longer le r k d).1

theorem Batch.matched (h : Batch log i j d data) (ok : Checked r k log n) (le : j ≤ n)
    (add : output q d = output p d ++ data) (unchanged : ∀ e, d ≠ e → output q e = output p e) :
    Matches r k i j p q := by
  refine ⟨h.order,?_⟩
  intro e
  rw [ok.core_eq le]
  by_cases eq : d = e
  · subst e
    rw [h.active]; exact add
  · rw [h.rest e eq,List.append_nil]
    exact unchanged e eq

theorem Unobserved.matched (h : Unobserved log i j) (ok : Checked r k log n) (le : j ≤ n)
    (p : Ports) : Matches r k i j p p := by
  refine ⟨h.1,?_⟩
  intro e
  rw [ok.core_eq le,h.empty,List.append_nil]

end JobChannel.HTTPS.Agent.Core
