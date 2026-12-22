import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessToolsOperands
import Harness.Proofs.ProcessSlotExtend

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Broker.Linked.Binary
open ToolsShared ToolsTrace Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

private structure Extension where
  am : AddrMode
  reg : BitVec 3
  count : Nat
  bytes : List UInt8
  valid : am.Valid
  code : ExtendEncoding reg am count bytes

private def moveMemMovzxSites : List (Nat × Extension) :=
  [(0x1b2, ⟨(.base 5 (.d8 0xd3)), 7, 1, _, (by decide),
      .plain 0xb6 1 (by decide) (by decide) (by decide)⟩),
   (0x31a, ⟨(.base 1 .none), 2, 1, _, (by decide),
      .rex 0xb6 1 (by decide) 0x44 (by decide) (by decide) (by decide)⟩),
   (0x3d0, ⟨(.base 1 .none), 6, 1, _, (by decide),
      .plain 0xb6 1 (by decide) (by decide) (by decide)⟩),
   (0x48c, ⟨(.sib 12 none 0 .none), 3, 1, _, (by decide),
      .rex 0xb6 1 (by decide) 0x41 (by decide) (by decide) (by decide)⟩),
   (0x540, ⟨(.sib 12 none 0 .none), 3, 1, _, (by decide),
      .rex 0xb6 1 (by decide) 0x41 (by decide) (by decide) (by decide)⟩),
   (0x5d2, ⟨(.base 6 .none), 7, 1, _, (by decide),
      .plain 0xb6 1 (by decide) (by decide) (by decide)⟩),
   (0x5f8, ⟨(.base 6 .none), 7, 1, _, (by decide),
      .plain 0xb6 1 (by decide) (by decide) (by decide)⟩),
   (0x830, ⟨(.base 14 .none), 1, 1, _, (by decide),
      .rex 0xb6 1 (by decide) 0x41 (by decide) (by decide) (by decide)⟩),
   (0x84b, ⟨(.base 15 .none), 2, 1, _, (by decide),
      .rex 0xb6 1 (by decide) 0x41 (by decide) (by decide) (by decide)⟩),
   (0x9ca, ⟨(.base 2 .none), 6, 1, _, (by decide),
      .plain 0xb6 1 (by decide) (by decide) (by decide)⟩),
   (0x9e3, ⟨(.base 1 .none), 6, 1, _, (by decide),
      .plain 0xb6 1 (by decide) (by decide) (by decide)⟩),
   (0xa60, ⟨(.base 1 .none), 0, 1, _, (by decide),
      .rex 0xb6 1 (by decide) 0x44 (by decide) (by decide) (by decide)⟩),
   (0xad1, ⟨(.base 2 .none), 1, 1, _, (by decide),
      .rex 0xb6 1 (by decide) 0x44 (by decide) (by decide) (by decide)⟩),
   (0xb00, ⟨(.base 1 .none), 0, 1, _, (by decide),
      .rex 0xb6 1 (by decide) 0x44 (by decide) (by decide) (by decide)⟩),
   (0xb3e, ⟨(.base 2 (.d8 0x1)), 5, 1, _, (by decide),
      .rex 0xb6 1 (by decide) 0x44 (by decide) (by decide) (by decide)⟩),
   (0xbf3, ⟨(.base 2 (.d8 0xff)), 3, 1, _, (by decide),
      .rex 0xb6 1 (by decide) 0x44 (by decide) (by decide) (by decide)⟩),
   (0xe63, ⟨(.base 0 (.d8 0xff)), 1, 1, _, (by decide),
      .rex 0xb6 1 (by decide) 0x44 (by decide) (by decide) (by decide)⟩),
   (0xf00, ⟨(.sib 6 (some 1) 0 .none), 7, 1, _, (by decide),
      .plain 0xb6 1 (by decide) (by decide) (by decide)⟩),
   (0xf50, ⟨(.sib 7 (some 1) 0 .none), 0, 1, _, (by decide),
      .plain 0xb6 1 (by decide) (by decide) (by decide)⟩),
   (0xf54, ⟨(.sib 6 (some 1) 0 .none), 0, 1, _, (by decide),
      .rex 0xb6 1 (by decide) 0x44 (by decide) (by decide) (by decide)⟩),
   (0xf94, ⟨(.base 7 .none), 0, 1, _, (by decide),
      .plain 0xb6 1 (by decide) (by decide) (by decide)⟩),
   (0xfa7, ⟨(.base 7 .none), 0, 1, _, (by decide),
      .plain 0xb6 1 (by decide) (by decide) (by decide)⟩),
   (0xfb4, ⟨(.base 6 .none), 1, 1, _, (by decide),
      .plain 0xb6 1 (by decide) (by decide) (by decide)⟩),
   (0xfd3, ⟨(.sib 7 (some 1) 0 .none), 1, 1, _, (by decide),
      .rex 0xb6 1 (by decide) 0x44 (by decide) (by decide) (by decide)⟩),
   (0xfd8, ⟨(.sib 6 (some 1) 0 .none), 2, 1, _, (by decide),
      .rex 0xb6 1 (by decide) 0x44 (by decide) (by decide) (by decide)⟩),
   (0x1170, ⟨(.sib 6 (some 1) 0 .none), 0, 1, _, (by decide),
      .rex 0xb6 1 (by decide) 0x44 (by decide) (by decide) (by decide)⟩),
   (0x11f0, ⟨(.sib 6 (some 1) 0 .none), 1, 1, _, (by decide),
      .rex 0xb6 1 (by decide) 0x44 (by decide) (by decide) (by decide)⟩),
   (0x1310, ⟨(.sib 1 (some 2) 0 .none), 6, 1, _, (by decide),
      .plain 0xb6 1 (by decide) (by decide) (by decide)⟩),
   (0x13d0, ⟨(.sib 8 (some 1) 0 .none), 2, 1, _, (by decide),
      .rex 0xb6 1 (by decide) 0x41 (by decide) (by decide) (by decide)⟩),
   (0x14d0, ⟨(.sib 9 (some 0) 0 .none), 1, 1, _, (by decide),
      .rex 0xb6 1 (by decide) 0x41 (by decide) (by decide) (by decide)⟩),
   (0x1553, ⟨(.sib 10 (some 2) 0 .none), 2, 1, _, (by decide),
      .rex 0xb6 1 (by decide) 0x45 (by decide) (by decide) (by decide)⟩),
   (0x1aad, ⟨(.sib 3 (some 15) 0 (.d8 0x8)), 0, 2, _, (by decide),
      .rex 0xb7 2 (by decide) 0x42 (by decide) (by decide) (by decide)⟩),
   (0x1e95, ⟨(.rip 0x2e374), 1, 1, _, (by decide),
      .plain 0xb6 1 (by decide) (by decide) (by decide)⟩),
   (0x1f76, ⟨(.base 0 .none), 1, 1, _, (by decide),
      .plain 0xb6 1 (by decide) (by decide) (by decide)⟩),
   (0x202f, ⟨(.base 5 (.d8 0x81)), 0, 1, _, (by decide),
      .plain 0xb6 1 (by decide) (by decide) (by decide)⟩)]

def moveMemMovzx : List Nat := moveMemMovzxSites.map Prod.fst

private def sameOperand (i : Nat) (am : AddrMode) (len n : Nat) : Bool :=
  match operandAt i with
  | .data m l w => decide (m = am ∧ l = len ∧ w = n)
  | _ => false

private theorem operandEq {i len n : Nat} {am : AddrMode}
    (h : sameOperand i am len n = true) : operandAt i = .data am len n := by
  cases e : operandAt i <;> simp [sameOperand, e] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

private def checkSite (p : Nat × Extension) : Bool :=
  rawAt p.1 == p.2.bytes && sameOperand p.1 p.2.am p.2.bytes.length p.2.count &&
    (liveOut p.1 &&& liveIn p.1 == liveOut p.1)

private theorem checked : moveMemMovzxSites.all checkSite = true := by
  kernel_rfl

theorem moveMemMovzx_cert (i : Nat) (h : i ∈ moveMemMovzx) : CertAt i := by
  unfold moveMemMovzx at h
  obtain ⟨⟨j, op⟩, mem, eq⟩ := List.mem_map.mp h
  change j = i at eq
  subst i
  have ok := List.all_eq_true.mp checked (j, op) mem
  simp only [checkSite, Bool.and_eq_true, beq_iff_eq] at ok
  have raw : rawAt j = op.bytes := ok.1.1
  have operand : operandAt j = .data op.am op.bytes.length op.count :=
    operandEq ok.1.2
  have flags : Enough (liveIn j) (liveOut j) := ok.2
  apply CertAt.of (forms := extendForm) extendTransport
  intro _ s ip access
  rw [Access, operand] at access
  rw [raw]
  refine ⟨(liveIn j).getLsbD, ⟨fun _ bit => bit, op.reg, op.am, op.count,
    op.valid, op.code, ?_⟩, fun _ bit => flags.bit bit⟩
  rw [ip]
  exact AccessibleBytes.span access

end JobChannel.HTTPS.Agent.ProcessTools.Certified
