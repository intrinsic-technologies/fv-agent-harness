import Harness.Proofs.ServiceDecodeCallee
import Harness.Proofs.ServiceDecodeHexFrame
import Harness.Proofs.ServiceDecodeQuoteOps
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}
open _root_.JobChannel.Harness.Tools
open ToolsArgs (hex4 HexResult escapeByte encodeScalar stringLoop)
variable {b z : UInt8} {out tail left : Bytes} {fuel : Nat} {y : Word}

def rawAt (i : Nat) := bump rawBase i
def tokenAt (i : Nat) := bump decoded (i+1)
def emitAt (i : Nat) (out : Bytes) := bump (tokenAt i) out.length
def unitSlot (s : X86.State σ) := frameAt s 44
def lowSlot (s : X86.State σ) := frameAt s 48
abbrev escapeMask : Word := 0x400000000002001

structure QuoteArgs (s : X86.State σ) : Prop extends CalleeArgs s where
  cur : (stackPtr s).toNat+8 ≤ (gpr s 7).toNat
  hi : (gpr s 7).toNat+24 ≤ 0x103ff0000
  offset : (0x1008a7750 ≤ (gpr s 6).toNat ∧ (gpr s 6).toNat+4 ≤ 0x1009e7770) ∨
    ((stackPtr s).toNat+8 ≤ (gpr s 6).toNat ∧ (gpr s 6).toNat+4 ≤ (gpr s 7).toNat)

def QuoteWrites (s : X86.State σ) (i k j : Nat) :=
  SpanAt (gpr s 7 + 8) 8 j ∨ SpanAt (gpr s 6) 4 j ∨
    (0x1009e7770 + i + 1 ≤ j ∧ j < 0x1009e7770 + k)

structure QuoteAt (s t : X86.State σ) (pc i k : Nat) (xs out : Bytes) : Prop
    extends Callee s t pc (QuoteWrites s i k) where
  info : QuoteArgs s
  fit : i + 1 + out.length ≤ k
  limit : k + xs.length ≤ 4194304
  source : Resident t.external (rawAt k) xs
  here : memLoad t.external (gpr s 7+8) 64 = rawAt k
  last : memLoad t.external (gpr s 7+16) 64 = rawAt (k+xs.length)
  offset : field32 t.external (gpr s 6) (i+1)
  bytes : Resident t.external (tokenAt i) out

structure Reading (s t : X86.State σ) (pc i k : Nat) (xs out : Bytes) : Prop
    extends QuoteAt s t pc i k xs out where
  cur : gpr t 3 = gpr s 7
  dst : gpr t 13 = emitAt i out
  zero : gpr t 12 = 0

structure Scanning (s t : X86.State σ) (pc i k : Nat) (xs out : Bytes) : Prop
    extends Reading s t pc i k xs out where
  mask : gpr t 7 = escapeMask
  slot : gpr t 6 = unitSlot s

omit [Bindings] in
theorem rawAt_nat (h : i ≤ 4194304) : (rawAt i).toNat = 0x100fe7db0+i := by
  have eq : rawBase.toNat = 0x100fe7db0 := rfl
  rw [rawAt,bump_nat _ _ (by omega),eq]

omit [Bindings] in
theorem tokenAt_nat (h : i ≤ 4194304) : (tokenAt i).toNat = 0x1009e7770+i+1 := by
  have eq : decoded.toNat = 0x1009e7770 := rfl
  rw [tokenAt,bump_nat _ _ (by omega),eq,Nat.add_assoc]

omit [Bindings] in
theorem rawAt_next (i : Nat) : rawAt (i+1) = rawAt i + 1 := bump_add _ i 1

omit [Bindings] in
theorem emitAt_next (i : Nat) (out : Bytes) (b : UInt8) :
    emitAt i (out ++ [b]) = emitAt i out + 1 := by
  rw [emitAt,List.length_append,bump_add]; rfl

theorem QuoteArgs.pos (h : QuoteArgs s) : (gpr s 7+8).toNat = (gpr s 7).toNat+8 :=
  bump_nat _ 8 (by have := h.hi; omega)

theorem QuoteArgs.endPos (h : QuoteArgs s) : (gpr s 7+16).toNat = (gpr s 7).toNat+16 :=
  bump_nat _ 16 (by have := h.hi; omega)

theorem QuoteArgs.unit (h : QuoteArgs s) : (unitSlot s).toNat = (stackPtr s).toNat-52 := by
  have := h.room.1
  rw [unitSlot,frameAt,← BitVec.sub_eq_add_neg]
  rw [sub_nat, h.room.sp 1 (by decide)]
  · change _ - 44 = _; omega
  · rw [h.room.sp 1 (by decide)]; change 44 ≤ _; omega

theorem QuoteArgs.low (h : QuoteArgs s) : (lowSlot s).toNat = (stackPtr s).toNat-56 := by
  have := h.room.1
  rw [lowSlot,frameAt,← BitVec.sub_eq_add_neg]
  rw [sub_nat, h.room.sp 1 (by decide)]
  · change _ - 48 = _; omega
  · rw [h.room.sp 1 (by decide)]; change 48 ≤ _; omega

theorem QuoteArgs.off (h : QuoteArgs s) (bound : k ≤ 4194304) :
    ∀ j, (stackPtr s).toNat ≤ j+48 → j < (stackPtr s).toNat+8 → ¬ QuoteWrites s i k j := by
  have := h.room.1
  have := h.pos
  have := h.cur
  have := h.offset
  unfold QuoteWrites SpanAt
  intros; omega

end JobChannel.HTTPS.Agent.ServiceElf.Decode
