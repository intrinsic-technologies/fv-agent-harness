import Harness.Proofs.Controller.DriveReserve
import Harness.Proofs.Controller.Prompt

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

structure Stable (s : X86.State σ) (x : Word) (raw : Bytes) : Prop where
  source : ByteSource s x raw
  ne : x ≠ 0
  range : x.toNat + raw.length ≤ seenAddr.toNat ∨
    bufferEnd ≤ x.toNat ∧ x.toNat + raw.length ≤ bottom.toNat

theorem Stable.move (h : Stable s x raw) (m : Delta s t hi) : Stable t x raw := by
  refine ⟨?_,h.ne,h.range⟩
  rcases h.range with l | ⟨low,high⟩
  · exact h.source.move m.change (Nat.le_trans l (by decide)) (by decide)
  · exact m.source h.source low high

theorem Stable.slice (src : ByteSource s x raw) (low : bufferEnd ≤ x.toNat)
    (high : x.toNat + raw.length ≤ bottom.toNat) : Stable s x raw := by
  have pos : 0 < bufferEnd := by decide
  exact ⟨src,fun bad => by rw [bad] at low; exact (Nat.not_le_of_lt pos) low,
    .inr ⟨low,high⟩⟩

structure Supply (s : X86.State σ) (x : Word) (n : Nat) (raw : Bytes) : Prop where
  build : ∀ pos, pos+n ≤ maxRequest → Fragment s x pos n raw
  safe : x.toNat + raw.length ≤ bottom.toNat ∨
    (stackPtr s).toNat ≤ x.toNat ∧ x.toNat + raw.length ≤ 2^64

theorem fragment (src : ByteSource s x raw) (above : bufferEnd ≤ x.toNat)
    (small : x.toNat + raw.length ≤ 2^64) (fit : pos + raw.length ≤ maxRequest) :
    Fragment s x pos raw.length raw := by
  have nonzero : x ≠ 0 := by
    intro e; rw [e] at above; exact (by decide : ¬ bufferEnd ≤ (0:Word).toNat) above
  have offset := requestOffset (pos := pos) (by omega)
  have cap : requestAddr.toNat + maxRequest = bufferEnd := rfl
  exact ⟨by rw [ite_eq_right nonzero],src,.inr (.inr ⟨by omega,small⟩)⟩

theorem Stable.supply (h : Stable s x raw) : Supply s x raw.length raw := by
  rcases h.range with low | ⟨above,high⟩
  · exact ⟨fun _ le => readyFragment h.source h.ne low (by omega),
      .inl (Nat.le_trans low (by decide))⟩
  · exact ⟨fun _ le => fragment h.source above (Nat.le_trans high (by decide)) le,.inl high⟩

theorem Supply.stack (src : ByteSource s x raw) (low : bufferEnd ≤ (stackPtr s).toNat)
    (start : (stackPtr s).toNat ≤ x.toNat) (fit : x.toNat + raw.length ≤ 2^64) :
    Supply s x raw.length raw :=
  ⟨fun _ h => fragment src (Nat.le_trans low start) fit h,.inr ⟨start,fit⟩⟩

theorem Supply.reserve (s : X86.State σ) (n : Nat) : Supply s 0 n [] :=
  ⟨fun pos _ => Controller.reserve s pos n,.inl (by decide)⟩

end Writing

end JobChannel.Controller
