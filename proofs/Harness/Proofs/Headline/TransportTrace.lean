import Harness.Proofs.Headline.TransportModel

set_option autoImplicit false
namespace Harness.Proofs.Headline.Transport

open Harness.Spec.Headline Kernel.Spec.PacketFilter
open JobChannel (Bytes)
open JobChannel.Network.TCP JobChannel.Network.Fixture

inductive Replayed (out : TransportStreams) : List ByteArray → TcpCursor → Prop where
  | nil : Replayed out [] {}
  | snoc {fs : List ByteArray} {c next : TcpCursor} {f : ByteArray} :
      Replayed out fs c → assembleFrame out c (frameLayout f) = some (next,f) →
      Replayed out (fs ++ [f]) next

variable {out later : TransportStreams} {fs : List ByteArray} {c : TcpCursor}

theorem Replayed.extend (r : Replayed out fs c) (more : ExtendsStreams out later) :
    Replayed later fs c := by
  induction r with
  | nil => exact .nil
  | snoc _ one ih => exact .snoc ih (assembleFrame_extends more one)

theorem Replayed.reconstruct (r : Replayed out fs c) :
    assemble (trafficPattern fs) out = some fs := by
  suffices ∀ rest, assembleFrom out c (trafficPattern rest) = some rest →
      assemble (trafficPattern (fs ++ rest)) out = some (fs ++ rest) by
    simpa using this [] rfl
  induction r with
  | nil => exact fun _ h => h
  | @snoc fs c next f _ one ih =>
    intro rest tail
    rw [List.append_assoc]
    exact ih (f :: rest) (assembleFrom_cons.mpr ⟨next,one,tail⟩)

def current (s : Socket) (syn : Bool) : TcpCursor :=
  ⟨s.prior.length + 1,startSeq s.seed,s.seed.port,syn⟩

def Matches (s : Socket) (cursor : TcpCursor) : Prop :=
  match s.phase with
  | .idle | .opening => cursor.count = s.prior.length ∧ cursor.wasSyn = false
  | .sentSyn => cursor = current s true
  | .online => cursor = current s false

structure Sound (s : Socket) : Prop where
  queue : Tracked (startSeq s.seed) s.input s.q s.frames.length
  path : ∃ cursor, Replayed s.streams s.frames cursor ∧ Matches s cursor

theorem Sound.initial : Sound {} :=
  ⟨Tracked.start 1 0,{},.nil,rfl,rfl⟩

variable {s : Socket}

theorem Sound.connect (h : Sound s) (seed : Seed) (phase : s.phase = .idle) :
    Sound (netConnect s seed) := by
  obtain ⟨cursor,r,m⟩ := h.path
  have more : ExtendsStreams s.streams (netConnect s seed).streams := by
    simp only [Socket.streams,phase,netConnect,ite_true,
      reduceCtorEq,ite_false]
    intro i bs atI
    exact ⟨bs,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atI).choose,atI],
      List.prefix_rfl⟩
  refine ⟨Tracked.start _ _,cursor,r.extend more,?_⟩
  simp only [Matches,phase] at m
  exact m

theorem Sound.callback (h : Sound s) (bytes : Bytes) (phase : s.phase = .online) :
    Sound (offer s bytes) := by
  obtain ⟨cursor,r,m⟩ := h.path
  have more : ExtendsStreams s.streams (offer s bytes).streams := by
    simp only [Socket.streams,offer,phase,reduceCtorEq,ite_false]
    exact extendLast _ _ _
  refine ⟨h.queue.offer bytes,cursor,r.extend more,?_⟩
  simpa only [Matches,offer,phase,current] using m

theorem Sound.close (h : Sound s) (phase : s.phase = .online) :
    Sound (netClose s) := by
  obtain ⟨cursor,r,m⟩ := h.path
  simp only [Matches,phase] at m
  subst cursor
  refine ⟨h.queue,current s false,?_,?_⟩
  · simpa only [Socket.streams,netClose,phase,reduceCtorEq,ite_false,ite_true] using r
  · simp [Matches,netClose,current]

end Harness.Proofs.Headline.Transport
