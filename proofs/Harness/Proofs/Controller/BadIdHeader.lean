import Harness.Proofs.Controller.BadIdLength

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

namespace Parsing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {cnt size calls idx seen off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

variable {tool : Harness.Tool} {stage : Limit} {offset height len : Nat}
  {more tail candidate pad after : Bytes} {m w y₀ z : X86.State σ}
open _root_.JobChannel.Harness

variable [StackModel σ] [Separate σ]

theorem splitId (p : Active img s 0x607) (f : parseCode.found img)
    (l : TagAt s size cnt idx pos calls seen tag) (r : InBounds size cnt idx pos calls seen)
    (src : Suffix s (pos+1) size raw) :
    BadRow img s ∨ ∃ name rest : Bytes,
      raw = name.length.toUInt8 :: (name ++ rest) ∧ JobChannel.fits idMax name.length := by
  have e := src.endAt
  cases raw with
  | nil => exact .inl (missingId p f l r.more (by simpa using e))
  | cons ch tail =>
    rw [List.length_cons] at e
    have eq : ch.toNat.toUInt8 = ch := by
      apply UInt8.toNat_inj.mp
      simp only [Nat.toUInt8,UInt8.toNat_ofNat',Nat.mod_eq_of_lt ch.toNat_lt]
    have bytes : Suffix s (pos+1) size (ch.toNat.toUInt8 :: tail) := by rw [eq]; exact src
    obtain ⟨a,pa,la,va⟩ := idLength p f l r bytes ch.toNat_lt
    obtain ⟨b,pb,eb,_⟩ := idSlot pa.atEnd f la r.limit (idLimit r.used)
    have lb := la.same eb
    have vb : gpr b 13 = word ch.toNat := by rw [eb,va]
    by_cases ok : JobChannel.fits idMax ch.toNat
    case neg =>
      have bad := badIdRange pb.atEnd f (lb.pending r.more) vb ch.toNat_lt ok
      exact .inl ((bad.before pb).before pa)
    by_cases enough : ch.toNat ≤ tail.length
    case neg =>
      obtain ⟨c,pc,lc,vc,no⟩ := idCheck pb.atEnd f lb vb ok
      have bad := shortId pc.atEnd f lc r.more vc no ok (by omega) (by omega) (sizeLimit r.fit)
      exact .inl (((bad.before pc).before pb).before pa)
    have len : (tail.take ch.toNat).length = ch.toNat := by
      rw [List.length_take,Nat.min_eq_left enough]
    exact .inr ⟨tail.take ch.toNat,tail.drop ch.toNat,by rw [len,eq,List.take_append_drop],
      by rw [len]; exact ok⟩

end Parsing

end JobChannel.Controller
