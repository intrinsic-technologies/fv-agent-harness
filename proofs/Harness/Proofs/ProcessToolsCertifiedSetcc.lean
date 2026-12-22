import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessSlotCond

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Broker.Linked.Binary
open ToolsShared ToolsTrace Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def setcc : List Nat :=
  [0xad, 0xb4, 0xbf, 0xc5, 0x13e, 0x145, 0x150, 0x156,
   0x1ed, 0x262, 0x268, 0x2c9, 0x2cf, 0x2ea, 0x3de, 0x3e6,
   0x54f, 0x556, 0x5c2, 0x817, 0x94e, 0x955, 0xa08, 0xc50,
   0xdd3, 0xec0, 0xfe6, 0xfed, 0x206d, 0x223b]

open X86Proofs.Lift

private structure Conditional where
  cc : BitVec 4
  bytes : List UInt8
  code : CondCode cc bytes

private def instruction : Nat → Conditional
  | 0xad | 0x13e => ⟨15, _, .set8Rex 0x40 0xc6 (by decide) (by decide)⟩
  | 0xb4 | 0x145 => ⟨14, _, .set8 0xc1 (by decide) (by decide)⟩
  | 0xbf | 0x150 | 0x817 | 0x94e => ⟨5, _, .set8 0xc0 (by decide) (by decide)⟩
  | 0xc5 | 0x156 => ⟨5, _, .set8 0xc2 (by decide) (by decide)⟩
  | 0x1ed => ⟨4, _, .set8 0xc0 (by decide) (by decide)⟩
  | 0x262 | 0x2c9 => ⟨15, _, .set8 0xc1 (by decide) (by decide)⟩
  | 0x268 | 0x2cf => ⟨14, _, .set8 0xc2 (by decide) (by decide)⟩
  | 0x2ea => ⟨7, _, .set8Rex 0x41 0xc6 (by decide) (by decide)⟩
  | 0x3de => ⟨2, _, .set8Rex 0x41 0xc0 (by decide) (by decide)⟩
  | 0x3e6 => ⟨5, _, .set8Rex 0x40 0xc6 (by decide) (by decide)⟩
  | 0x54f => ⟨2, _, .set8Rex 0x41 0xc2 (by decide) (by decide)⟩
  | 0x556 => ⟨5, _, .set8Rex 0x41 0xc7 (by decide) (by decide)⟩
  | 0x5c2 => ⟨4, _, .set8Rex 0x40 0xc7 (by decide) (by decide)⟩
  | 0x955 => ⟨4, _, .set8 0xc1 (by decide) (by decide)⟩
  | 0xa08 => ⟨4, _, .set8Rex 0x41 0xc5 (by decide) (by decide)⟩
  | 0xc50 => ⟨3, _, .set8Rex 0x41 0xc0 (by decide) (by decide)⟩
  | 0xdd3 => ⟨2, _, .set8 0xc1 (by decide) (by decide)⟩
  | 0xec0 => ⟨3, _, .set8 0xc2 (by decide) (by decide)⟩
  | 0xfe6 => ⟨4, _, .set8Rex 0x41 0xc2 (by decide) (by decide)⟩
  | 0xfed => ⟨5, _, .set8Rex 0x41 0xc1 (by decide) (by decide)⟩
  | 0x206d => ⟨4, _, .set8Rex 0x41 0xc7 (by decide) (by decide)⟩
  | _ => ⟨9, _, .set8Rex 0x41 0xc7 (by decide) (by decide)⟩

private def checkReg (i : Nat) : Bool :=
  rawAt i == (instruction i).bytes &&
    (condFlags (instruction i).cc).all (fun f => (liveIn i).getLsbD (statusBit f)) &&
    (liveOut i &&& liveIn i == liveOut i)

private theorem checked : setcc.all checkReg = true := by
  kernel_rfl

theorem setcc_cert (i : Nat) (h : i ∈ setcc) : CertAt i := by
  have ok := List.all_eq_true.mp checked i h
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
