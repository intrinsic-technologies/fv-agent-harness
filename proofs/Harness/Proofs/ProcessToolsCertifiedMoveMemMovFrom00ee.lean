import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessToolsOperands
import Harness.Proofs.ProcessSlotLoadFormsProof
import Harness.Proofs.ProcessSlotStoreAll

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Broker.Linked.Binary
open ToolsShared ToolsTrace Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

open Kernel.Proofs.Direct.UserStepBus (LoadForm StoreEncoding)

private structure Movement where
  am : AddrMode
  len : Nat
  bits : Nat
  bytes : List UInt8
  code : (∃ dst update, LoadForm bytes am len bits dst update) ∨
    (∃ src, StoreEncoding am len bytes bits src)

private def asLoad {am : AddrMode} {len bits : Nat} {bytes : List UInt8}
    {dst : BitVec 5} {update : BitVec bits → BitVec 64 → BitVec 64}
    (code : LoadForm bytes am len bits dst update) : Movement :=
  ⟨am, len, bits, bytes, .inl ⟨dst, update, code⟩⟩

private def asStore {am : AddrMode} {len bits : Nat} {bytes : List UInt8}
    {src : Operand bits ⊕ BitVec bits}
    (code : StoreEncoding am len bytes bits src) : Movement :=
  ⟨am, len, bits, bytes, .inr ⟨src, code⟩⟩

private def moveMemMovFrom00eeSites : List (Nat × Movement) :=
  [(0xee, asLoad (.r32Rex 0x44 (by decide) 7 (.base 5 (.d8 0xd4))
      (by decide) (by decide) (by decide))),
   (0x1f2, asStore (.mov_m8_r8_norex 0 (.base 5 (.d8 0xd3))
      (by decide) (by decide) (by decide))),
   (0x1f5, asLoad (.r32Low 0 (.rip 0xbe0d)
      (by decide) (by decide) (by decide))),
   (0x214, asStore (.mov_m8_r8_rex 0x40 (by decide) 6 (.base 2 .none)
      (by decide) (by decide) (by decide))),
   (0x291, asLoad (.r32Rex 0x44 (by decide) 0 (.rip 0xbd70)
      (by decide) (by decide) (by decide))),
   (0x2fc, asLoad (.r32Low 7 (.rip 0xbd06)
      (by decide) (by decide) (by decide))),
   (0x471, asStore (.mov_m32_r32_low 7 (.base 5 (.d8 0xc4))
      (by decide) (by decide) (by decide))),
   (0x59b, asStore (.mov_m8_imm8_rex 0x41 (by decide) (.base 9 .none)
      (by decide) (by decide) (by decide) 0x0)),
   (0x59f, asStore (.mov_m8_imm8_rex 0x41 (by decide) (.base 8 .none)
      (by decide) (by decide) (by decide) 0x0)),
   (0x5a3, asStore (.mov_m8_imm8 (.base 1 .none)
      (by decide) (by decide) (by decide) 0x0)),
   (0x5ac, asLoad (.r32Rex 0x44 (by decide) 4 (.base 5 (.d8 0xc4))
      (by decide) (by decide) (by decide))),
   (0x663, asStore (.mov_m32_r32 0x44 (by decide) 3 (.base 5 (.d8 0xc0))
      (by decide) (by decide) (by decide))),
   (0x784, asLoad (.r32Rex 0x44 (by decide) 4 (.base 5 (.d8 0xc4))
      (by decide) (by decide) (by decide))),
   (0x788, asLoad (.r32Rex 0x44 (by decide) 3 (.base 5 (.d8 0xc0))
      (by decide) (by decide) (by decide))),
   (0x7fd, asStore (.mov_m32_imm32 (.base 5 (.d32 0xfffffe80))
      (by decide) (by decide) (by decide) 0x726f772f)),
   (0x810, asStore (.mov_m8_imm8 (.base 5 (.d32 0xfffffe84))
      (by decide) (by decide) (by decide) 0x6b)),
   (0x8e4, asStore (.mov_m8_imm8_rex 0x42 (by decide) (.sib 5 (some 8) 0 (.d32 0xfffffe80))
      (by decide) (by decide) (by decide) 0x2f)),
   (0x97e, asStore (.mov_m8_imm8_rex 0x43 (by decide) (.sib 14 (some 15) 0 .none)
      (by decide) (by decide) (by decide) 0x0)),
   (0xadb, asStore (.mov_m8_imm8 (.base 6 .none)
      (by decide) (by decide) (by decide) 0x0)),
   (0xb78, asStore (.mov_m8_r8_rex 0x44 (by decide) 1 (.base 6 .none)
      (by decide) (by decide) (by decide))),
   (0xbcc, asStore (.mov_m8_r8_rex 0x44 (by decide) 5 (.base 6 .none)
      (by decide) (by decide) (by decide))),
   (0xce1, asStore (.mov_m32_r32_low 0 (.base 5 (.d8 0xbc))
      (by decide) (by decide) (by decide))),
   (0xd08, asLoad (.r32Low 1 (.base 5 (.d8 0xd4))
      (by decide) (by decide) (by decide))),
   (0xd11, asLoad (.r32Low 0 (.base 5 (.d8 0xbc))
      (by decide) (by decide) (by decide))),
   (0xd77, asStore (.mov_m8_r8_norex 1 (.base 6 .none)
      (by decide) (by decide) (by decide))),
   (0xdb8, asStore (.mov_m8_r8_norex 2 (.base 6 .none)
      (by decide) (by decide) (by decide))),
   (0xde7, asStore (.mov_m8_r8_norex 2 (.base 6 .none)
      (by decide) (by decide) (by decide))),
   (0xee0, asStore (.mov_m32_r32_low 1 (.base 6 .none)
      (by decide) (by decide) (by decide))),
   (0xf04, asStore (.mov_m8_r8_rex 0x40 (by decide) 7 (.sib 0 (some 1) 0 .none)
      (by decide) (by decide) (by decide))),
   (0xf30, asStore (.mov_m8_r8_rex 0x40 (by decide) 6 (.sib 0 (some 1) 0 .none)
      (by decide) (by decide) (by decide))),
   (0x1014, asStore (.mov_m64_imm32 0x48 (by decide) (.base 7 (.d8 0x8))
      (by decide) (by decide) (by decide) 0x0)),
   (0x101c, asStore (.mov_m32_imm32 (.base 7 (.d8 0x18))
      (by decide) (by decide) (by decide) 0x0)),
   (0x107a, asStore (.mov_m32_r32_low 3 (.base 5 (.d8 0xe0))
      (by decide) (by decide) (by decide))),
   (0x107d, asStore (.mov_m32_imm32 (.base 5 (.d8 0xe4))
      (by decide) (by decide) (by decide) 0x4)),
   (0x1153, asStore (.mov_m32_imm32 (.base 7 (.d8 0x18))
      (by decide) (by decide) (by decide) 0x1)),
   (0x1175, asStore (.mov_m8_r8_rex 0x44 (by decide) 0 (.sib 0 (some 1) 0 .none)
      (by decide) (by decide) (by decide))),
   (0x11d1, asStore (.mov_m32_imm32 (.base 7 (.d8 0x18))
      (by decide) (by decide) (by decide) 0x1)),
   (0x11f5, asStore (.mov_m8_r8_rex 0x44 (by decide) 1 (.sib 0 (some 1) 0 .none)
      (by decide) (by decide) (by decide))),
   (0x1238, asStore (.mov_m32_imm32 (.base 7 (.d8 0x18))
      (by decide) (by decide) (by decide) 0x1)),
   (0x1250, asStore (.mov_m8_r8_rex 0x40 (by decide) 6 (.sib 0 (some 2) 0 .none)
      (by decide) (by decide) (by decide))),
   (0x12bd, asStore (.mov_m8_r8_rex 0x44 (by decide) 3 (.base 1 (.d8 0xff))
      (by decide) (by decide) (by decide))),
   (0x12f4, asStore (.mov_m32_imm32 (.base 7 (.d8 0x18))
      (by decide) (by decide) (by decide) 0x1)),
   (0x1314, asStore (.mov_m8_r8_rex 0x40 (by decide) 6 (.sib 0 (some 2) 0 .none)
      (by decide) (by decide) (by decide))),
   (0x137a, asStore (.mov_m8_r8_rex 0x45 (by decide) 3 (.base 8 (.d8 0xff))
      (by decide) (by decide) (by decide))),
   (0x13b4, asStore (.mov_m32_imm32 (.base 7 (.d8 0x18))
      (by decide) (by decide) (by decide) 0x1)),
   (0x13d5, asStore (.mov_m8_r8_norex 2 (.sib 0 (some 1) 0 .none)
      (by decide) (by decide) (by decide))),
   (0x1412, asStore (.mov_m32_imm32 (.base 7 (.d8 0x18))
      (by decide) (by decide) (by decide) 0x1)),
   (0x1430, asStore (.mov_m8_imm8 (.sib 0 (some 2) 0 .none)
      (by decide) (by decide) (by decide) 0x2d)),
   (0x1477, asStore (.mov_m8_r8_rex 0x41 (by decide) 3 (.base 9 (.d8 0xff))
      (by decide) (by decide) (by decide))),
   (0x14ad, asStore (.mov_m32_imm32 (.base 7 (.d8 0x18))
      (by decide) (by decide) (by decide) 0x1)),
   (0x14d5, asStore (.mov_m8_r8_rex 0x41 (by decide) 1 (.sib 8 (some 0) 0 .none)
      (by decide) (by decide) (by decide))),
   (0x1570, asStore (.mov_m32_imm32 (.base 7 (.d8 0x18))
      (by decide) (by decide) (by decide) 0x1)),
   (0x1590, asStore (.mov_m8_r8_rex 0x44 (by decide) 2 (.sib 1 (some 3) 0 .none)
      (by decide) (by decide) (by decide))),
   (0x17cf, asStore (.mov_m32_r32 0x44 (by decide) 4 (.base 5 (.d8 0xd4))
      (by decide) (by decide) (by decide))),
   (0x1807, asStore (.mov_m8_imm8_rex 0x41 (by decide) (.sib 12 (some 6) 0 .none)
      (by decide) (by decide) (by decide) 0x2f)),
   (0x181b, asStore (.mov_m8_imm8_rex 0x41 (by decide) (.sib 12 (some 6) 0 .none)
      (by decide) (by decide) (by decide) 0x0)),
   (0x183c, asLoad (.r32Rex 0x44 (by decide) 4 (.base 5 (.d8 0xd4))
      (by decide) (by decide) (by decide))),
   (0x1849, asLoad (.r32Rex 0x41 (by decide) 6 (.sib 14 (some 0) 0 (.d8 0x8))
      (by decide) (by decide) (by decide))),
   (0x1863, asLoad (.r32Rex 0x44 (by decide) 4 (.base 5 (.d8 0xd4))
      (by decide) (by decide) (by decide))),
   (0x1ba7, asLoad (.r32Low 6 (.base 5 (.d8 0x90))
      (by decide) (by decide) (by decide)))]

def moveMemMovFrom00ee : List Nat := moveMemMovFrom00eeSites.map Prod.fst

private def sameOperand (i : Nat) (am : AddrMode) (len n : Nat) : Bool :=
  match operandAt i with
  | .data m l w => decide (m = am ∧ l = len ∧ w = n)
  | _ => false

private theorem operandEq {i len n : Nat} {am : AddrMode}
    (h : sameOperand i am len n = true) : operandAt i = .data am len n := by
  cases e : operandAt i <;> simp [sameOperand, e] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

private def checkSite (p : Nat × Movement) : Bool :=
  rawAt p.1 == p.2.bytes && sameOperand p.1 p.2.am p.2.len (p.2.bits / 8) &&
    (liveOut p.1 &&& liveIn p.1 == liveOut p.1)

private theorem checked : moveMemMovFrom00eeSites.all checkSite = true := by
  kernel_rfl

theorem moveMemMovFrom00ee_cert (i : Nat) (h : i ∈ moveMemMovFrom00ee) : CertAt i := by
  unfold moveMemMovFrom00ee at h
  obtain ⟨⟨j, op⟩, mem, eq⟩ := List.mem_map.mp h
  change j = i at eq
  subst i
  have ok := List.all_eq_true.mp checked (j, op) mem
  simp only [checkSite, Bool.and_eq_true, beq_iff_eq] at ok
  have raw : rawAt j = op.bytes := ok.1.1
  have operand : operandAt j = .data op.am op.len (op.bits / 8) :=
    operandEq ok.1.2
  have flags : Enough (liveIn j) (liveOut j) := ok.2
  rcases op.code with ⟨dst, update, enc⟩ | ⟨src, enc⟩
  · apply CertAt.of (forms := loadForm) loadTransport
    intro _ s ip access
    rw [Access, operand] at access
    letI : Bindings := Slot3.profile
    rw [raw]
    refine ⟨(liveIn j).getLsbD, ⟨op.am, op.len, op.bits, dst, update, enc, ?_, rfl⟩,
      fun _ bit => flags.bit bit⟩
    refine DataLoadPre.mk (s := s) (len := op.bits / 8)
      (addr := fun u => op.am.addr u (offsetBy s.RIP op.len)) rfl ?_
    rw [ip]
    exact AccessibleBytes.read access
  · apply CertAt.of (forms := storeForm) storeTransport
    intro _ s ip access
    rw [Access, operand] at access
    letI : Bindings := Slot3.profile
    rw [raw]
    refine ⟨(liveIn j).getLsbD, ⟨op.am, op.len, op.bits, src, enc, ?_, rfl⟩,
      fun _ bit => flags.bit bit⟩
    refine DataStorePre.mk (s := s) (len := op.bits / 8)
      (addr := fun u => op.am.addr u (offsetBy s.RIP op.len)) rfl ?_
    rw [ip]
    exact AccessibleBytes.write access

end JobChannel.HTTPS.Agent.ProcessTools.Certified
