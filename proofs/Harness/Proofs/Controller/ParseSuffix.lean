import Harness.Proofs.Controller.ParseSafe
import Harness.Proofs.Broker.InitRoom
import Harness.Proofs.Broker.Decode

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
variable [DataModel σ] {cnt size calls idx seen next off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

structure Suffix (s : X86.State σ) (pos size : Nat) (bs : Bytes) : Prop where
  bytes : Resident s.external (bump replyAddr pos) bs
  endAt : pos + bs.length = size
  bound : size ≤ replyMax

variable {p : Limit}

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem offset (le : pos ≤ replyMax) :
    (bump replyAddr pos).toNat = replyAddr.toNat + pos := by
  have small : replyAddr.toNat + replyMax < 2^64 := by decide
  exact bumpNat (by omega)

theorem Suffix.fit (suf : Suffix s pos size raw) : pos + raw.length ≤ replyMax :=
  Nat.le_trans (Nat.le_of_eq suf.endAt) suf.bound

theorem Suffix.addr (suf : Suffix s pos size raw) :
    (bump replyAddr pos).toNat = replyAddr.toNat + pos :=
  offset (Nat.le_trans (Nat.le_add_right pos _) suf.fit)

theorem Suffix.cut (suf : Suffix s pos size (d ++ rest)) :
    Suffix s (pos + d.length) size rest := by
  have e := suf.endAt
  rw [List.length_append] at e
  refine ⟨?_,by omega,suf.bound⟩
  rw [bump_add]
  exact suf.bytes.tail

theorem Suffix.tail (suf : Suffix s pos size (ch :: rest)) :
    Suffix s (pos+1) size rest := Suffix.cut (d := [ch]) suf

theorem Suffix.first (suf : Suffix s pos size (ch :: raw)) :
    memLoad s.external (bump replyAddr pos) 8 = ch.toBitVec := by
  have e := resident8 suf.bytes 0 (by simp)
  rw [bump_zero] at e
  exact e

theorem Suffix.little (suf : Suffix s pos size (le32 n ++ rest)) (small : n < 2^32) :
    memLoad s.external (bump replyAddr pos) 32 = word32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [natWord32 small]
  exact (resident32 (xs := rest) (x := n.toUInt8) (y := (n/256).toUInt8)
    (z := (n/65536).toUInt8) (w := (n/16777216).toUInt8) suf.bytes).trans (le32_exact small)

end

theorem Suffix.move (r : Suffix s pos size raw) (h : Patch s t p) (a : Safe p) :
    Suffix t pos size raw := by
  have valid := r.fit
  have first : usedAddr.toNat ≤ replyAddr.toNat := by decide
  have last : replyAddr.toNat+replyMax = row 0 := by decide
  have small : row 0 ≤ 2^64 := by decide
  have e := r.addr
  exact ⟨h.bytes r.bytes (by omega) (fun _ _ _ => a.before (by omega) (by omega)),
    r.endAt,r.bound⟩

theorem Suffix.read (r : Suffix s pos size raw) (m : Storage s) (j : Nat)
    (fit : j ≤ raw.length) : DataReadable s (bump replyAddr pos) j := by
  have valid := r.fit
  have low : seenAddr.toNat ≤ replyAddr.toNat := by decide
  have high : replyAddr.toNat+replyMax ≤ seenAddr.toNat+0x3450a0 := by decide
  have e := r.addr
  exact m.read _ _ (by omega) (by omega)

theorem Suffix.prefix (r : Suffix s pos size (d ++ rest)) (m : Storage s) :
    ByteSource s (bump replyAddr pos) d := by
  refine ⟨?_,r.bytes.head⟩
  intro i lt
  have valid := r.fit
  rw [List.length_append] at valid
  have low : seenAddr.toNat ≤ replyAddr.toNat := by decide
  have high : replyAddr.toNat+replyMax ≤ seenAddr.toNat+0x3450a0 := by decide
  rw [← bump_add]
  have e := offset (pos := pos+i) (by omega)
  exact m.read _ _ (by omega) (by omega)

end Parsing

end JobChannel.Controller
