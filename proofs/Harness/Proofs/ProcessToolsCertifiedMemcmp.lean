import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessToolsOperands
import Harness.Proofs.ProcessSlotReadAlu

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Broker.Linked.Binary
open ToolsShared ToolsTrace
open Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

private structure CompareRead where
  off : Nat
  am : AddrMode
  len : Nat
  width : Nat
  bytes : List UInt8
  encoding : ∀ (s : CPU) (known : Nat → Bool), ∃ eff,
    ReadAlu.Encoding s am len width bytes eff ∧
    _root_.Harness.Proofs.ProcessSlotTransport.after known eff 0 = true ∧
    _root_.Harness.Proofs.ProcessSlotTransport.after known eff 6 = true

private def cmpByte (i : Nat) (am : AddrMode) (imm : UInt8)
    (hv : am.Valid := by unfold AddrMode.Valid; decide)
    (hx : am.rexX = 0 := by rfl) (hb : am.rexB = 0 := by rfl) : CompareRead :=
  ⟨i, am, 3 + am.tail.length, 1, _, fun _ _ =>
    ⟨_, .cmp_m8_imm8 am hv hx hb imm, rfl, rfl⟩⟩

private def cmpByteRex (i : Nat) (rex : UInt8) (am : AddrMode) (imm : UInt8)
    (hr : RexPrefix rex.toBitVec := by unfold RexPrefix; decide)
    (hv : am.Valid := by unfold AddrMode.Valid; decide)
    (hx : rexX rex.toBitVec = am.rexX := by rfl)
    (hb : rexB rex.toBitVec = am.rexB := by rfl) : CompareRead :=
  ⟨i, am, 4 + am.tail.length, 1, _, fun _ _ =>
    ⟨_, .cmp_m8_imm8_rex rex hr am hv hx hb imm, rfl, rfl⟩⟩

private def cmpReads : List CompareRead :=
  [cmpByte 0xe4 (.base 5 (.d8 0xd3)) 0x06,
   ⟨0x1be, _, 7, 4, _, fun _ _ =>
     ⟨_, .cmp_m32_imm8 (.rip 0xbe53) trivial rfl rfl 0, rfl, rfl⟩⟩,
   cmpByte 0x398 (.base 1 .none) 0x9f,
   cmpByte 0x3ba (.base 1 .none) 0x90,
   cmpByte 0x3c8 (.base 1 .none) 0x8f,
   cmpByte 0x3f3 (.base 1 .none) 0xa0,
   cmpByteRex 0x505 0x41 (.sib 12 none 0 .none) 0x9f,
   cmpByteRex 0x526 0x41 (.sib 12 none 0 .none) 0x90,
   cmpByteRex 0x535 0x41 (.sib 12 none 0 .none) 0x8f,
   cmpByteRex 0x563 0x41 (.sib 12 none 0 .none) 0xa0,
   cmpByte 0x5dc (.sib 7 (some 2) 0 .none) 0,
   cmpByte 0x5fe (.sib 7 (some 2) 0 .none) 0,
   cmpByte 0x62b (.base 2 .none) 0x7b,
   ⟨0x685, _, 4, 8, _, fun _ _ =>
     ⟨_, .cmp_r64_m64 0x48 (by unfold RexWPrefix; decide) 0 (.base 5 (.d8 0xd0))
       (by unfold AddrMode.Valid; decide) rfl rfl, rfl, rfl⟩⟩,
   cmpByte 0x68f (.base 0 .none) 0x2c,
   ⟨0x6ba, _, 4, 8, _, fun _ _ =>
     ⟨_, .cmp_r64_m64 0x48 (by unfold RexWPrefix; decide) 0 (.base 5 (.d8 0xd0))
       (by unfold AddrMode.Valid; decide) rfl rfl, rfl, rfl⟩⟩,
   cmpByte 0x6c4 (.base 0 .none) 0x3a,
   cmpByte 0x7c1 (.rip 0xb8f8) 0,
   cmpByte 0x809 (.rip 0xb8b0) 0x2f,
   cmpByteRex 0x883 0x41 (.base 14 (.d8 1)) 0x2e,
   cmpByteRex 0x895 0x42 (.sib 5 (some 8) 0 (.d32 0xfffffe7f)) 0x2f,
   ⟨0x94a, _, 4, 4, _, fun _ _ =>
     ⟨_, .cmp_m32_imm8 (.base 5 (.d8 0xc4)) (by unfold AddrMode.Valid; decide)
       rfl rfl 0, rfl, rfl⟩⟩,
   cmpByte 0x9b8 (.base 1 .none) 0x7d,
   cmpByte 0x9d4 (.sib 6 (some 2) 0 .none) 0,
   cmpByte 0x9e9 (.sib 6 (some 2) 0 .none) 0,
   ⟨0xa04, _, 4, 8, _, fun _ _ =>
     ⟨_, .cmp_m64_r64 0x48 (by unfold RexWPrefix; decide) 0 (.base 5 (.d8 0xc8))
       (by unfold AddrMode.Valid; decide) rfl rfl, rfl, rfl⟩⟩,
   cmpByteRex 0xa64 0x41 (.sib 8 (some 2) 0 .none) 0,
   cmpByte 0xa82 (.base 1 .none) 0x22,
   cmpByteRex 0xb04 0x43 (.sib 8 (some 14) 0 .none) 0,
   cmpByteRex 0xcc3 0x41 (.base 8 .none) 0x5c,
   cmpByteRex 0xcdb 0x41 (.base 9 .none) 0x75,
   cmpByte 0xf80 (.sib 7 (some 0) 0 (.d8 1)) 0,
   ⟨0xfa0, _, 2, 1, _, fun _ _ =>
     ⟨_, .cmp_r8_m8 0 (by decide) (.base 6 .none)
       (by unfold AddrMode.Valid; decide) rfl rfl, rfl, rfl⟩⟩,
   cmpByte 0x11a0 (.sib 6 (some 1) 0 (.d8 1)) 0,
   cmpByteRex 0x1814 0x41 (.sib 12 (some 6) 0 .none) 0x2f,
   cmpByteRex 0x1acb 0x42 (.sib 3 (some 15) 0 (.d8 0xa)) 4,
   ⟨0x1b26, _, 8, 8, _, fun _ _ =>
     ⟨_, .cmp_m64_imm8 0x48 (by unfold RexWPrefix; decide) (.rip 0xa4da)
       trivial rfl rfl 0, rfl, rfl⟩⟩,
   ⟨0x2068, _, 5, 2, _, fun _ _ =>
     ⟨_, .cmp_m16_imm8 (.base 5 (.d8 0x80)) (by unfold AddrMode.Valid; decide)
       rfl rfl 0, rfl, rfl⟩⟩]

private def testReads : List CompareRead :=
  [⟨0x1d5f, _, 4, 1, _, fun _ _ =>
    ⟨_, .test_m8_imm8 (.base 5 (.d8 0x80)) (by unfold AddrMode.Valid; decide)
      rfl rfl 0x7f, rfl, rfl⟩⟩]

def aluMemCmp : List Nat := cmpReads.map CompareRead.off
def aluMemTest : List Nat := testReads.map CompareRead.off

private def matchesRead (x : CompareRead) : Bool :=
  match operandAt x.off with
  | .data am len width => decide (am = x.am ∧ len = x.len ∧ width = x.width)
  | _ => false

private def checkRead (x : CompareRead) : Bool :=
  rawAt x.off == x.bytes && matchesRead x && (liveOut x.off &&& 0x41 == liveOut x.off)

private theorem cmpReads_checked : cmpReads.all checkRead = true := by kernel_rfl
private theorem testReads_checked : testReads.all checkRead = true := by kernel_rfl

private theorem readOperand {x : CompareRead} (ok : matchesRead x = true) :
    operandAt x.off = .data x.am x.len x.width := by
  cases e : operandAt x.off <;> simp [matchesRead, e] at ok
  obtain ⟨rfl, rfl, rfl⟩ := ok
  rfl

private theorem compareRead_pre {x : CompareRead} {s : CPU} (ok : matchesRead x = true)
    (ip : s.RIP = pcAt x.off) (access : ToolsTrace.Access x.off s) :
    DataLoadPre s.RIP (fun t => x.am.addr t (offsetBy s.RIP x.len)) x.width s := by
  unfold ToolsTrace.Access at access
  rw [readOperand ok] at access
  refine ⟨rfl, ?_⟩
  rw [ip]
  exact AccessibleBytes.read access

private theorem compareBit {b : Nat} (on : (0x41 : BitVec 64).getLsbD b = true) :
    b = 0 ∨ b = 6 := by
  have eq : (0x41 : BitVec 64) = BitVec.twoPow 64 0 ||| BitVec.twoPow 64 6 := by decide
  rw [eq] at on
  simp [BitVec.getLsbD_twoPow] at on
  omega

private theorem compareRead_cert {xs : List CompareRead} (ok : xs.all checkRead = true)
    (i : Nat) (h : i ∈ xs.map CompareRead.off) : CertAt i := by
  obtain ⟨x, mem, rfl⟩ := List.mem_map.mp h
  have check := List.all_eq_true.mp ok x mem
  simp only [checkRead, Bool.and_eq_true, beq_iff_eq] at check
  have mask : Enough 0x41 (liveOut x.off) := check.2
  apply CertAt.of (forms := ReadAlu.Form) ReadAlu.transport
  intro _ s ip access
  letI : Bindings := Slot3.profile
  obtain ⟨eff, enc, cf, zf⟩ := x.encoding s (liveIn x.off).getLsbD
  rw [check.1.1]
  refine ⟨_root_.Harness.Proofs.ProcessSlotTransport.after (liveIn x.off).getLsbD eff,
    ⟨x.am, x.len, x.width, eff, enc, compareRead_pre check.1.2 ip access, fun _ bit => bit⟩, ?_⟩
  intro b bit
  rcases compareBit (mask.bit bit) with rfl | rfl
  · exact cf
  · exact zf

theorem aluMemCmp_cert (i : Nat) (h : i ∈ aluMemCmp) : CertAt i :=
  compareRead_cert cmpReads_checked i h

theorem aluMemTest_cert (i : Nat) (h : i ∈ aluMemTest) : CertAt i :=
  compareRead_cert testReads_checked i h

end JobChannel.HTTPS.Agent.ProcessTools.Certified
