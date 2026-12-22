import Harness.Proofs.Headline.TransportModel
import Harness.Proofs.ServiceObservable

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Network.Fixture (Seed)
open _root_.Harness.Proofs.ServiceObservable
open _root_.Harness.Spec.ServiceSecurity (slotCpu ByteSource)
open _root_.Harness.Spec.ServiceSlot (SlotCPU pcAt)
open scoped JobChannel.Startup.Virtual

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n m : Nat} {cfg : FilterConfig} {z : Socket}

def callbackData (r : KernelRun) (t : Nat) : Bytes :=
  let cpu := (r.state (t+1)).cpu
  serviceBytes r (t+1) (Kernel.Spec.Machine.gpr cpu 6) (Kernel.Spec.Machine.gpr cpu 2).toNat

def callbackEntry (r : KernelRun) (t : Nat) : Bool :=
  serviceArrival r t ServiceSite.sendBlock && mbedPc (r.state t).cpu.RIP

def Quiet (r : KernelRun) (t : Nat) : Prop :=
  serviceArrival r t ServiceSite.connect = false ∧ callbackEntry r t = false

theorem Quiet.of_inactive {t : Nat}
    (inactive : serviceUser r t = false ∨ serviceUser r (t+1) = false) : Quiet r t := by
  rcases inactive with h | h <;> simp [Quiet,callbackEntry,serviceArrival,h]

theorem callbackDistinct {t : Nat} (arrive : callbackEntry r t = true) :
    serviceArrival r t ServiceSite.connect = false := by
  simp only [callbackEntry,Bool.and_eq_true] at arrive
  obtain ⟨entry,_⟩ := arrive
  have send := (arrival_iff.mp entry).2.2
  apply Bool.eq_false_iff.mpr
  intro connect
  exact (by decide : pcAt ServiceSite.sendBlock ≠ pcAt ServiceSite.connect)
    (send.symm.trans (arrival_iff.mp connect).2.2)

theorem callbackSource {t : Nat} {caller : SlotCPU} (arrive : callbackEntry r t = true)
    (args : bioArguments caller (slotCpu r (t+1))) :
    let cpu := slotCpu r (t+1)
    ByteSource cpu (Kernel.Spec.Machine.gpr cpu 6) (callbackData r t) ∧
      (callbackData r t).length = (Kernel.Spec.Machine.gpr cpu 2).toNat := by
  simp only [callbackEntry,Bool.and_eq_true] at arrive
  obtain ⟨entry,_⟩ := arrive
  have send : (slotCpu r (t+1)).RIP = pcAt ServiceSite.sendBlock := (arrival_iff.mp entry).2.2
  obtain ⟨_,_,_,_,_,_,_,source,_⟩ := args (.inl send)
  obtain ⟨bs,src,len⟩ := source send
  have eq : callbackData r t = bs := by
    change serviceBytes r (t+1) (Kernel.Spec.Machine.gpr (slotCpu r (t+1)) 6)
      (Kernel.Spec.Machine.gpr (slotCpu r (t+1)) 2).toNat = bs
    rw [← len]
    exact serviceBytes_of_resident src.data
  rw [eq]
  exact ⟨src,len⟩

private def lastOffer (xs : TransportStreams) (bs : Bytes) : TransportStreams :=
  ((xs.reverse.headD [] ++ bs) :: xs.reverse.drop 1).reverse

private theorem lastOffer_eq (xs : TransportStreams) (before bs : Bytes) :
    lastOffer (xs ++ [before]) bs = xs ++ [before ++ bs] := by
  simp [lastOffer]

private def unpack (xs : List (List Bytes)) : TransportStreams :=
  (xs.reverse.map List.reverse).map List.flatten

private theorem unpack_more (xs : List (List Bytes)) (bs : Bytes) :
    unpack ((bs :: xs.headD []) :: xs.drop 1) = lastOffer (unpack xs) bs := by
  cases xs with
  | nil => simp [lastOffer,unpack]
  | cons active done =>
    change unpack ((bs :: active) :: done) = lastOffer (unpack (active :: done)) bs
    have split : unpack (active :: done) = unpack done ++ [active.reverse.flatten] := by
      simp [unpack]
    rw [split,lastOffer_eq]
    simp [unpack]

private theorem observed_next (r : KernelRun) (k n : Nat) :
    tlsTransportOut r k (n+1) =
      if serviceArrival r (k+n) ServiceSite.connect then tlsTransportOut r k n ++ [[]]
      else if callbackEntry r (k+n) then lastOffer (tlsTransportOut r k n) (callbackData r (k+n))
      else tlsTransportOut r k n := by
  unfold tlsTransportOut tlsTransportBuffers
  rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
  unfold observeTransport callbackEntry
  split
  · simp
  split
  · exact unpack_more _ _
  · rfl

structure Recorded (r : KernelRun) (k n : Nat) (cfg : FilterConfig) (z : Socket) : Prop where
  reach : Reach cfg z
  exactOffers : tlsTransportOut r k n = z.streams

theorem Recorded.initial (r : KernelRun) (k : Nat) (cfg : FilterConfig) :
    Recorded r k 0 cfg {} := ⟨.initial,rfl⟩

theorem Recorded.quiet (h : Recorded r k n cfg z) (q : Quiet r (k+n)) :
    Recorded r k (n+1) cfg z := by
  refine ⟨h.reach,?_⟩
  rw [observed_next,q.1,q.2]
  exact h.exactOffers

theorem Recorded.interval (h : Recorded r k n cfg z) (le : n ≤ m)
    (q : ∀ i, n ≤ i → i < m → Quiet r (k+i)) : Recorded r k m cfg z := by
  induction le with
  | refl => exact h
  | @step i le ih =>
    exact (ih (fun j lo hi => q j lo (by omega))).quiet (q i le (by omega))

theorem Recorded.connect (h : Recorded r k n cfg z) (idle : z.phase = .idle)
    (arrive : serviceArrival r (k+n) ServiceSite.connect = true) (seed : Seed) :
    Recorded r k (n+1) cfg (netConnect z seed) := by
  refine ⟨.next (.connect seed) h.reach idle,?_⟩
  rw [observed_next,arrive,ite_eq_left rfl,h.exactOffers]
  simp [Socket.streams,netConnect,idle]

theorem Recorded.callback (h : Recorded r k n cfg z) (online : z.phase = .online)
    (arrive : callbackEntry r (k+n) = true) :
    Recorded r k (n+1) cfg (offer z (callbackData r (k+n))) := by
  refine ⟨.next (.callback _) h.reach online,?_⟩
  rw [observed_next,callbackDistinct arrive,arrive,h.exactOffers]
  simp [Socket.streams,offer,online,lastOffer_eq]

def Internal : _root_.Harness.Proofs.Headline.Transport.Action → Prop
  | .connect _ | .callback _ => False
  | _ => True

theorem streams_internal (a : _root_.Harness.Proofs.Headline.Transport.Action) (ok : Enabled z a) (internal : Internal a) :
    (_root_.Harness.Proofs.Headline.Transport.step cfg z a).streams = z.streams := by
  cases a with
  | connect _ | callback _ => exact False.elim internal
  | syn win =>
    rcases (show z.phase = .opening ∨ z.phase = .sentSyn from ok) with h | h <;>
      simp [_root_.Harness.Proofs.Headline.Transport.step,sendSyn,Socket.streams,h]
  | handshake rcv win =>
    change z.phase = .sentSyn at ok
    simp [_root_.Harness.Proofs.Headline.Transport.step,_root_.Harness.Proofs.Headline.Transport.control,Socket.streams,ok]
  | poll event =>
    change z.phase = .online at ok
    cases event <;> simp [_root_.Harness.Proofs.Headline.Transport.step,pollOnce,onAck,_root_.Harness.Proofs.Headline.Transport.control,Socket.streams,ok]
  | update rcv win | fin rcv win =>
    change z.phase = .online at ok
    simp [_root_.Harness.Proofs.Headline.Transport.step,xportRecv,_root_.Harness.Proofs.Headline.Transport.control,Socket.streams,ok]
  | close =>
    change z.phase = .online at ok
    simp [_root_.Harness.Proofs.Headline.Transport.step,netClose,Socket.streams,ok]
  | send _ | copy _ | silent => rfl

theorem Recorded.internal (h : Recorded r k n cfg z) (a : _root_.Harness.Proofs.Headline.Transport.Action)
    (ok : Enabled z a) (internal : Internal a) : Recorded r k n cfg (_root_.Harness.Proofs.Headline.Transport.step cfg z a) :=
  ⟨.next a h.reach ok,h.exactOffers.trans (streams_internal a ok internal).symm⟩

theorem Recorded.extendsAt (h : Recorded r k n cfg z) (le : n ≤ m) :
    ExtendsStreams z.streams (tlsTransportOut r k m) := by
  rw [← h.exactOffers]
  exact transport_extends _ _ le

end JobChannel.HTTPS.Agent.ServiceElf.Transport
