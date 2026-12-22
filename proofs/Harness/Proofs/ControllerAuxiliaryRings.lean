import Harness.Proofs.ControllerTransferReceipts
import Harness.Proofs.SpecSupport.Controller.OutboxLane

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

structure Sender (f : Flow) (c : Traffic.Channel) (seen : Bytes) : Prop where
  ready : Outbox.Ready seen c
  drain : Outbox.Drainable f c seen

theorem Sender.empty (f : Flow) : Sender f (Traffic.start []) [] :=
  ⟨Outbox.initial,Outbox.start _⟩

theorem Sender.total (h : Sender f c old) : produced c = old := h.ready.total

def Receiver (c : Traffic.Channel) (raw seen : Bytes) :=
  ∃ buf, Vacant buf ∧ c = Traffic.Atomic.state buf raw seen

theorem Receiver.empty (raw : Bytes) : Receiver (Traffic.start raw) raw [] :=
  ⟨_,Traffic.Atomic.vacant,rfl⟩

theorem Receiver.total (h : Receiver c raw old) : c.received = old := by
  obtain ⟨_,_,rfl⟩ := h
  rfl

structure Offer (d : Pipe) (s : CPU) (v : BitVec 64) (data : Bytes) : Prop where
  len : data.length = copied s v
  success : data ≠ [] →
    (gpr s 7).toNat = d.fd ∧ (gpr s 2).toNat = data.length ∧
    data.length ≤ chunkMax ∧ Resident s.external (gpr s 6) data

theorem Offer.send (w : Offer d s v data) (lane : Outbox.Lane d f peer)
    (a : Sender f c old) :
    ∃ c', Outbox.Event f s v c c' ∧ Sender f c' (old ++ data) := by
  by_cases eq : data = []
  · subst data
    rw [List.append_nil]
    exact ⟨c,.none c w.len.symm,a⟩
  obtain ⟨fd,size,cap,src⟩ := w.success eq
  have good : Good data := ⟨List.length_pos_iff.mpr eq,cap⟩
  obtain ⟨xs,buf,empty,drain⟩ := a.drain
  have block : Outbox.put f (xs.foldl (Traffic.act f) c) (gpr s 7).toNat (gpr s 2).toNat data =
      Traffic.Atomic.state (buf.store data) [] old := by
    rw [drain,fd,size]
    exact lane.enqueue empty good
  have amount : (Outbox.put f (xs.foldl (Traffic.act f) c)
      (gpr s 7).toNat (gpr s 2).toNat data).remaining.length + data.length = data.length := by
    rw [block]; exact Nat.zero_add _
  have event := Outbox.Event.write (f := f) (s := s) (c := c) (v := v)
    xs data size.symm src (by rw [←w.len]; exact amount)
  have ready := (a.ready.after f xs).put f (gpr s 7).toNat (gpr s 2).toNat data amount
  rw [block] at event ready
  rw [List.take_length] at ready
  exact ⟨_,event,ready,lane.drain empty good⟩

structure Accept (d : Pipe) (s : CPU) (data : Bytes) : Prop where
  success : data ≠ [] → (gpr s 7).toNat = d.fd ∧ data.length ≤ (gpr s 2).toNat ∧
    (gpr s 2).toNat ≤ chunkMax

theorem Accept.take (w : Accept d s data) (lane : Inbox.Lane d f peer)
    (a : Receiver c (data ++ unused) old) :
    ∃ c', Inbox.Event f c (gpr s 7).toNat (gpr s 2).toNat data c' ∧
      Receiver c' unused (old ++ data) := by
  by_cases eq : data = []
  · subst data
    rw [List.nil_append] at a
    rw [List.append_nil]
    exact ⟨c,.none _ _ _,a⟩
  obtain ⟨fd,len,cap⟩ := w.success eq
  obtain ⟨buf,empty,rfl⟩ := a
  obtain ⟨next,ready,step⟩ := lane.commit (rest := unused) (seen := old) empty len cap
  rw [fd]
  exact ⟨_,step,next,ready,rfl⟩

end JobChannel.HTTPS.Agent.Core
