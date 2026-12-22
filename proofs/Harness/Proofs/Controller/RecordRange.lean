import Harness.Proofs.Controller.RecordPiece
import Harness.Proofs.Controller.ParseRecord
import Harness.Proofs.Controller.ParseKeys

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
variable [DataModel σ] {ed : Edition} {level off len count tag slot yes no : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}
variable {idx seen size : Nat} {tool : Harness.Tool} {out gap : Bytes} {l : Label}

open Parsing

structure InData (x : Word) (n : Nat) : Prop where
  low : bufferEnd ≤ x.toNat
  high : x.toNat+n ≤ seenAddr.toNat + 0x3450a0

section
omit [Bindings]

theorem InData.above (h : InData x n) : seenAddr.toNat ≤ x.toNat :=
  Nat.le_trans (by decide) h.low

theorem InData.below (h : InData x n) : x.toNat+n ≤ bottom.toNat :=
  Nat.le_trans h.high (by decide)

theorem InData.field (lt : i < 8) (ok : off + 4 ≤ 16 := by decide) :
    InData (Parsing.field i off) 4 := by
  have lo : bufferEnd ≤ row 0 := by decide
  have hi : row 8 ≤ seenAddr.toNat + 0x3450a0 := by decide
  have a := rowOrder (Nat.zero_le i)
  have b := rowOrder (i := i+1) (j := 8) lt
  rw [rowNext] at b
  constructor <;> rw [rowNat lt (by omega)] <;> omega

theorem InData.id (lt : k < 4096) (ok : off + n ≤ 65 := by decide) :
    InData (idByte k off) n := by
  have lo : bufferEnd ≤ key 0 := by decide
  have hi : key 4096 ≤ seenAddr.toNat + 0x3450a0 := by decide
  have a := keyOrder (Nat.zero_le k)
  have b := keyOrder (i := k+1) (j := 4096) lt
  rw [keyNext] at b
  constructor <;> rw [idNat lt (by omega)] <;> omega

theorem InData.reply (fit : pos + n ≤ replyMax) : InData (bump replyAddr pos) n := by
  have lo : bufferEnd ≤ replyAddr.toNat := by decide
  have hi : replyAddr.toNat + replyMax ≤ seenAddr.toNat + 0x3450a0 := by decide
  constructor <;> rw [Parsing.offset (pos := pos) (by omega)] <;> omega

theorem InData.result (fit : n ≤ Harness.resultMax) : InData resultAddr n :=
  ⟨by decide,Nat.le_trans (Nat.add_le_add_left fit _) (by decide)⟩

theorem fieldPlus (i off : Nat) : field i 0 + word off = field i off := by
  unfold field
  rw [Nat.add_zero,word,word,word,BitVec.ofNat_add]

end

theorem InData.read (h : InData x n) (m : Storage s) : DataReadable s x n :=
  m.read _ _ h.above h.high

theorem InData.stable (h : InData x raw.length) (m : Storage s)
    (mem : Resident s.external x raw) : Stable s x raw := by
  refine Stable.slice ⟨?_,mem⟩ h.low h.below
  intro i lt
  have top := h.below
  have small := bottom.isLt
  have start := h.above
  have end_ := h.high
  refine m.read _ _ ?_ ?_ <;> rw [bumpNat (by omega)] <;> omega

theorem fieldLoad (q : Delta s t hi) (lt : idx < 8) (ok : off + 4 ≤ 16 := by decide) :
    memLoad t.external (field idx off) 32 = memLoad s.external (field idx off) 32 :=
  q.load (InData.field lt ok).low (InData.field lt ok).below

end Writing

end JobChannel.Controller
