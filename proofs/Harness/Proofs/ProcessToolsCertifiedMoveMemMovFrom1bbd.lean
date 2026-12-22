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

private def moveMemMovFrom1bbdSites : List (Nat × Movement) :=
  [(0x1bbd, asLoad (.r32Low 6 (.base 5 (.d8 0x90))
      (by decide) (by decide) (by decide))),
   (0x1bd3, asLoad (.r32Low 6 (.base 5 (.d8 0x90))
      (by decide) (by decide) (by decide))),
   (0x1bf5, asLoad (.r32Low 6 (.base 5 (.d8 0x94))
      (by decide) (by decide) (by decide))),
   (0x1c90, asLoad (.r32Low 0 (.base 5 (.d8 0xd0))
      (by decide) (by decide) (by decide))),
   (0x1c93, asStore (.mov_m32_r32_low 0 (.base 5 (.d8 0x80))
      (by decide) (by decide) (by decide))),
   (0x1c96, asStore (.mov_m32_imm32 (.base 5 (.d8 0x84))
      (by decide) (by decide) (by decide) 0x1)),
   (0x1d10, asStore (.mov_m32_imm32 (.base 5 (.d8 0x80))
      (by decide) (by decide) (by decide) 0x0)),
   (0x1d7c, asLoad (.r32Low 0 (.base 5 (.d8 0x80))
      (by decide) (by decide) (by decide))),
   (0x20e3, asLoad (.r32Low 7 (.base 5 (.d8 0xd4))
      (by decide) (by decide) (by decide))),
   (0x211c, asStore (.mov_m64_imm32 0x48 (by decide) (.base 5 (.d32 0xffffff78))
      (by decide) (by decide) (by decide) 0x0)),
   (0x2151, asStore (.mov_m64_imm32 0x48 (by decide) (.base 5 (.d32 0xffffff60))
      (by decide) (by decide) (by decide) 0x0)),
   (0x215c, asStore (.mov_m64_imm32 0x48 (by decide) (.base 5 (.d32 0xffffff68))
      (by decide) (by decide) (by decide) 0x40)),
   (0x2167, asStore (.mov_m32_imm32 (.base 5 (.d32 0xffffff70))
      (by decide) (by decide) (by decide) 0x0))]

def moveMemMovFrom1bbd : List Nat := moveMemMovFrom1bbdSites.map Prod.fst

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

private theorem checked : moveMemMovFrom1bbdSites.all checkSite = true := by
  kernel_rfl

theorem moveMemMovFrom1bbd_cert (i : Nat) (h : i ∈ moveMemMovFrom1bbd) : CertAt i := by
  unfold moveMemMovFrom1bbd at h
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
