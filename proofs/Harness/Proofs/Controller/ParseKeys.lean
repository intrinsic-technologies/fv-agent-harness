import Harness.Proofs.Controller.ParseSafe
import Harness.Proofs.Controller.UtfState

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

structure KeyAt (s : X86.State σ) (k : Nat) (d : Bytes) : Prop where
  limit : k < 4096
  fits : JobChannel.fits Harness.idMax d.length
  length : memLoad s.external (idByte k 0) 8 = d.length.toUInt8.toBitVec
  bytes : Resident s.external (idByte k 1) d

structure Known (s : X86.State σ) (keys : List Bytes) : Prop where
  fit : keys.length ≤ 4096
  count : memLoad s.external seenAddr 32 = word32 keys.length
  table : ∀ i, ∀ h : i < keys.length, KeyAt s i keys[i]

variable {p : Limit}

theorem KeyAt.keep (q : KeyAt s k d) (h : Patch s t p) (a : Safe p)
    (prior : key (k+1) ≤ p.names) : KeyAt t k d := by
  have kept := h.idKept a q.limit prior
  have base := idNat (off := 1) q.limit (by decide)
  have high := keyOrder (i := k+1) (j := 4096) q.limit
  rw [keyNext] at high prior
  have low := keyOrder (Nat.zero_le k)
  have last : key 4096 ≤ 2^64 := by decide
  have len : d.length ≤ 64 := q.fits.2
  refine ⟨q.limit,q.fits,kept.trans q.length,h.bytes q.bytes (by omega) ?_⟩
  intro x le lt
  exact a.identifiers (by omega) (by omega) (by omega)

theorem Known.keep (r : Known s keys) (h : Patch s t p) (a : Safe p)
    (off : p.count = false) (prior : key keys.length ≤ p.names) : Known t keys :=
  ⟨r.fit,(h.countKept a off).trans r.count, fun i hi =>
    (r.table i hi).keep h a (Nat.le_trans (keyOrder (i := i+1) hi) prior)⟩

theorem Known.push (r : Known s keys) (h : Patch s t (names keys.length))
    (last : KeyAt t keys.length d) (num : memLoad t.external seenAddr 32 = word32 (keys.length+1)) :
    Known t (keys ++ [d]) := by
  refine ⟨?_,?_,?_⟩
  · simp only [List.length_append,List.length_singleton]; exact last.limit
  · simp only [List.length_append,List.length_singleton]; exact num
  intro i hi
  by_cases lt : i < keys.length
  · rw [List.getElem_append_left lt]
    exact (r.table i lt).keep h (nameSafe _) (keyOrder (i := i+1) lt)
  have eq : i = keys.length := by simp only [List.length_append,List.length_singleton] at hi; omega
  subst i
  simpa only [List.getElem_append_right (Nat.le_refl keys.length), Nat.sub_self,
    List.getElem_cons_zero] using last

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Known.empty (eq : memLoad s.external seenAddr 32 = 0) : Known s [] :=
  ⟨by decide,eq,fun _ h => by simp at h⟩

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem encodeSize (h : n < 256) : n.toUInt8.toNat = n := Nat.mod_eq_of_lt h

omit [Bindings] in
theorem widenByte (h : n < 256) : n.toUInt8.toBitVec.setWidth 64 = word n := by
  rw [UTF8.byteWord,encodeSize h]

omit [Bindings] in
theorem lowByte (h : n < 256) : (word n).setWidth 8 = n.toUInt8.toBitVec := by
  rw [← widenByte h,octet_wide]

end Parsing

end JobChannel.Controller
