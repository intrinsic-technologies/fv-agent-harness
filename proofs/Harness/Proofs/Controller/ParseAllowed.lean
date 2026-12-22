import Harness.Proofs.Controller.ParseKeys
import Harness.Proofs.Controller.ParseLayout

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

def digit (x : UInt8) : Bool :=
  !decide (((((x.toBitVec.setWidth 64 + -58#64).setWidth 32).setWidth 64).setWidth 8).toNat ≤ 245)

def letter (x : UInt8) : Bool :=
  !decide (((x.toBitVec &&& 223) + 165).toNat ≤ 229)

omit [Bindings] in
theorem allowed (ch : UInt8) (h : Harness.idChar ch = true) :
    digit ch = true ∨ letter ch = true ∨ ch = 95 ∨ ch = 45 := by
  have check : ∀ j : Fin 256, Harness.idChar j.val.toUInt8 = true →
      digit j.val.toUInt8 = true ∨ letter j.val.toUInt8 = true ∨
      j.val.toUInt8 = 95 ∨ j.val.toUInt8 = 45 := by decide +kernel
  have back : ch.toNat.toUInt8 = ch := UInt8.toNat_inj.mp (encodeSize ch.toNat_lt)
  have test := check ⟨ch.toNat,ch.toNat_lt⟩
  change Harness.idChar ch.toNat.toUInt8 = true → digit ch.toNat.toUInt8 = true ∨
    letter ch.toNat.toUInt8 = true ∨ ch.toNat.toUInt8 = 95 ∨ ch.toNat.toUInt8 = 45 at test
  rw [back] at test
  exact test h

omit [Bindings] in
theorem endTest (lt : i < 2^64) (small : n < 2^64) :
    (((-word n + (word i <<< 0) + 0) + 1) == 1) = decide (i = n) := by
  rw [BitVec.shiftLeft_zero,plus_zero]
  have iff : -word n + word i + 1 = 1 ↔ word i = word n := by
    rw [show (-word n + word i + 1 = 1) ↔ (-word n + word i + 1 = -word n + word n + 1) by
      rw [BitVec.add_comm (-word n) (word n),BitVec.add_neg_eq_sub,BitVec.sub_self,BitVec.zero_add]]
    exact (BitVec.add_left_inj _).trans (BitVec.add_right_inj _)
  by_cases same : i = n
  · rw [beq_iff_eq.mpr (iff.mpr (by rw [same])),decide_eq_true same]
  · rw [beq_eq_false_iff_ne.mpr (fun eq => distinct lt small same (iff.mp eq)),decide_eq_false same]

omit [Bindings] in
theorem sourceIndex (x : Word) (i : Nat) :
    x + (word (i+1) <<< 0) + -1#64 = bump x i := by
  rw [BitVec.shiftLeft_zero,← successor,← BitVec.add_assoc,BitVec.add_neg_eq_sub]
  exact BitVec.add_sub_cancel _ _

end Parsing

end JobChannel.Controller
