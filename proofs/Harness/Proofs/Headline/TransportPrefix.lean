import Harness.Proofs.Headline.TransportSound

set_option autoImplicit false
namespace Harness.Proofs.Headline.Transport

open Harness.Spec.Headline Kernel.Spec.PacketFilter
open JobChannel (Bytes)
open JobChannel.Network.TCP JobChannel.Network.Fixture

theorem streams_extend (cfg : FilterConfig) (s : Socket) (a : Action) (en : Enabled s a) :
    ExtendsStreams s.streams (step cfg s a).streams := by
  cases a with
  | connect seed =>
    change s.phase = .idle at en
    simp only [Socket.streams,step,netConnect,en,reduceCtorEq,ite_false,ite_true]
    intro i bs atI
    exact ⟨bs,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atI).choose,atI],
      List.prefix_rfl⟩
  | syn _ =>
    change s.phase = .opening ∨ s.phase = .sentSyn at en
    rcases en with phase | phase <;> simp [Socket.streams,step,sendSyn,phase,ExtendsStreams.refl]
  | handshake _ _ =>
    change s.phase = .sentSyn at en
    simp [Socket.streams,step,control,en,ExtendsStreams.refl]
  | callback _ =>
    change s.phase = .online at en
    simp only [Socket.streams,step,offer,en,reduceCtorEq,ite_false]
    exact extendLast _ _ _
  | poll event =>
    change s.phase = .online at en
    cases event with
    | reply _ _ => simp [Socket.streams,step,pollOnce,control,en,ExtendsStreams.refl]
    | _ => exact ExtendsStreams.refl _
  | update _ _ | fin _ _ | close =>
    change s.phase = .online at en
    simp [Socket.streams,step,control,xportRecv,netClose,en,ExtendsStreams.refl]
  | _ => exact ExtendsStreams.refl _

theorem at_most_one (cfg : FilterConfig) (s : Socket) (a : Action) :
    (step cfg s a).frames.length ≤ s.frames.length + 1 := by
  cases a with
  | poll event =>
    cases event <;> simp [step,pollOnce,control,onAck]
  | _ => simp [step,netConnect,sendSyn,control,offer,xportSend,push,xportRecv,netClose]

variable {s : Socket} {cfg : FilterConfig}

theorem Reach.reconstruct_prefix (reach : Reach cfg s) {fs : List ByteArray}
    (pre : fs <+: s.frames) (cap : fs.length ≤ 1048576) :
    assemble (trafficPattern fs) s.streams = some fs := by
  induction reach with
  | initial => exact assemble_prefix pre (Reach.reconstruct (cfg := cfg) (.initial) (by decide))
  | @next s a h enabled ih =>
    by_cases old : fs.length ≤ s.frames.length
    · have sub := List.prefix_of_prefix_length_le pre (frames_prefix cfg s a) old
      exact assembleFrom_extends (cursor := {}) (streams_extend cfg s a enabled) (ih sub)
    · have lim : (step cfg s a).frames.length ≤ 1048576 := by
        have := at_most_one cfg s a
        omega
      exact assemble_prefix pre ((Reach.next a h enabled).reconstruct lim)

theorem Reach.wireFromTls {r : JobChannel.HTTPS.Agent.KernelRun} {t : Nat} (reach : Reach cfg s)
    (pre : wire r t <+: s.frames) (cap : (wire r t).length ≤ 1048576)
    (offers : ExtendsStreams s.streams (transportAt r t)) : WireFromTls r t :=
  assembleFrom_extends (cursor := {}) offers (reach.reconstruct_prefix pre cap)

end Harness.Proofs.Headline.Transport
