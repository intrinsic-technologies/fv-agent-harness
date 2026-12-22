import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessSlotCond
import Harness.Proofs.ProcessToolsOperands
import Harness.Proofs.ProcessSlotCondLoad

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Broker.Linked.Binary
open ToolsShared ToolsTrace Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def cmovcc : List Nat :=
  [0x95, 0x12b, 0x245, 0x26d, 0x2b0, 0x2d4, 0x361, 0x4ca,
   0x64d, 0x7bc, 0xc6e, 0xda9, 0xff4, 0x10b1, 0x114a, 0x11c5,
   0x11ea, 0x122a, 0x12eb, 0x13ab, 0x1403, 0x14a4, 0x154f, 0x1867,
   0x1b85, 0x1ce0]

open X86Proofs.Lift

private structure Conditional where
  cc : BitVec 4
  bytes : List UInt8
  code : CondCode cc bytes

private def instruction : Nat → Conditional
  | 0x95 | 0x12b | 0x245 | 0x2b0 => ⟨3, _, .cmov32Rex 0x41 0xd5 (by decide) (by decide)⟩
  | 0x26d => ⟨4, _, .cmov32Rex 0x41 0xc1 (by decide) (by decide)⟩
  | 0x2d4 => ⟨4, _, .cmov32Rex 0x41 0xc6 (by decide) (by decide)⟩
  | 0x361 => ⟨2, _, .cmov32Rex 0x44 0xcf (by decide) (by decide)⟩
  | 0x4ca => ⟨2, _, .cmov32Rex 0x44 0xd8 (by decide) (by decide)⟩
  | 0x64d => ⟨4, _, .cmov64 0x48 0xd0 (by decide) (by decide)⟩
  | 0xc6e => ⟨5, _, .cmov32Rex 0x45 0xe9 (by decide) (by decide)⟩
  | 0xda9 => ⟨2, _, .cmov32Rex 0x41 0xcb (by decide) (by decide)⟩
  | 0xff4 => ⟨5, _, .cmov32Rex 0x41 0xc0 (by decide) (by decide)⟩
  | 0x10b1 => ⟨8, _, .cmov64 0x4c 0xf8 (by decide) (by decide)⟩
  | 0x114a | 0x13ab => ⟨7, _, .cmov64 0x49 0xca (by decide) (by decide)⟩
  | 0x11c5 | 0x12eb | 0x1403 => ⟨7, _, .cmov64 0x49 0xd2 (by decide) (by decide)⟩
  | 0x11ea => ⟨2, _, .cmov64 0x48 0xd1 (by decide) (by decide)⟩
  | 0x122a => ⟨7, _, .cmov64 0x49 0xd1 (by decide) (by decide)⟩
  | 0x14a4 => ⟨7, _, .cmov64 0x48 0xc6 (by decide) (by decide)⟩
  | 0x154f => ⟨6, _, .cmov64 0x49 0xd8 (by decide) (by decide)⟩
  | 0x1867 => ⟨4, _, .cmov32Rex 0x44 0xe0 (by decide) (by decide)⟩
  | 0x1b85 => ⟨4, _, .cmov64 0x48 0xf0 (by decide) (by decide)⟩
  | _ => ⟨2, _, .cmov64 0x4c 0xe8 (by decide) (by decide)⟩

private def checkReg (i : Nat) : Bool :=
  rawAt i == (instruction i).bytes &&
    (condFlags (instruction i).cc).all (fun f => (liveIn i).getLsbD (statusBit f)) &&
    (liveOut i &&& liveIn i == liveOut i)

private theorem checked : cmovcc.all (fun i => i == 0x7bc || checkReg i) = true := by
  kernel_rfl

private theorem loadCert : CertAt 0x7bc := by
  have raw : rawAt 0x7bc = [0x48, 0x0f, 0x45, 0x45, 0x98] := by kernel_rfl
  have op : operandAt 0x7bc = .data (.base 5 (.d8 0x98)) 5 8 := by kernel_rfl
  have flags : Enough (liveIn 0x7bc) (liveOut 0x7bc) := by unfold Enough; kernel_rfl
  have known : KnownCondition (liveIn 0x7bc).getLsbD 5 := by
    unfold KnownCondition
    decide +kernel
  apply CertAt.of (forms := condLoadForm) condLoadTransport
  intro _ s ip access
  rw [Access, op] at access
  letI : Bindings := Slot3.profile
  refine ⟨(liveIn 0x7bc).getLsbD, ⟨5, .base 5 (.d8 0x98), 5, 8, ?_, known, ?_, rfl⟩,
    fun _ bit => flags.bit bit⟩
  · rw [raw]
    exact .cmov64 0x48 (by decide) 0 (.base 5 (.d8 0x98)) (by decide) (by decide) (by decide)
  · refine DataLoadPre.mk (s := s) (len := 8)
      (addr := fun u => (AddrMode.base 5 (.d8 0x98)).addr u (offsetBy s.RIP 5)) rfl ?_
    rw [ip]
    exact AccessibleBytes.read access

theorem cmovcc_cert (i : Nat) (h : i ∈ cmovcc) : CertAt i := by
  have check := List.all_eq_true.mp checked i h
  simp only [Bool.or_eq_true, beq_iff_eq] at check
  rcases check with rfl | ok
  · exact loadCert
  simp only [checkReg, Bool.and_eq_true, beq_iff_eq] at ok
  have enc : CondCode (instruction i).cc (rawAt i) := by
    rw [ok.1.1]
    exact (instruction i).code
  have known : KnownCondition (liveIn i).getLsbD (instruction i).cc :=
    fun f hf => List.all_eq_true.mp ok.1.2 f hf
  have flags : Enough (liveIn i) (liveOut i) := ok.2
  exact CertAt.of (forms := condForm) condTransport fun _ _ _ _ =>
    ⟨(liveIn i).getLsbD, ⟨_, enc, known, rfl⟩, fun _ bit => flags.bit bit⟩

end JobChannel.HTTPS.Agent.ProcessTools.Certified
