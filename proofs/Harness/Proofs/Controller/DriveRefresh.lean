import Harness.Proofs.Controller.DriveConstants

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
  {origin a b root : X86.State σ} {x y v sp fp : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

theorem Stable.literal (h : Stable s x raw) (m : Binary.Change s t lo hi)
    (bound : seenAddr.toNat ≤ lo) (below : x.toNat < bufferEnd) : Stable t x raw := by
  have top : x.toNat + raw.length ≤ seenAddr.toNat :=
    h.range.resolve_right (fun r => (Nat.not_le_of_lt below) r.1)
  have c := m.expand bound (Nat.le_refl _)
  exact ⟨h.source.move c top (by decide),h.ne,h.range⟩

theorem Constants.later (r : Constants s ed) (m : Binary.Change s t lo hi)
    (bound : seenAddr.toNat ≤ lo) : Constants t ed := by
  refine ⟨fun l => (r.string l).literal m bound ?_,
    fun tool => (r.names tool).literal m bound ?_,fun tool => (r.lengths tool).literal m bound ?_⟩
  · cases ed <;> cases l <;> simp only [constantAt, Edition.isCompact, Bool.false_eq_true, ite_true, ite_false] <;> decide
  · cases ed <;> cases tool <;> simp only [toolAddr, constantAt, Edition.isCompact, Bool.false_eq_true, ite_true, ite_false] <;> decide
  · cases ed <;> cases tool <;> simp only [toolAddr, constantAt, Edition.isCompact, Bool.false_eq_true, ite_true, ite_false] <;> decide

end Writing

end JobChannel.Controller
