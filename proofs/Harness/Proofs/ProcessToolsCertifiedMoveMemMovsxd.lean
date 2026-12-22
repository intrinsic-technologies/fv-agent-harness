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

private def moveMemMovsxdSites : List (Nat × Extension) :=
  [(0x1c64, ⟨(.base 5 (.d8 0xd4)), 7, 4, _, (by decide),
      .dword 0x48 (by decide) (by decide) (by decide)⟩),
   (0x1cb9, ⟨(.base 5 (.d8 0xd0)), 7, 4, _, (by decide),
      .dword 0x48 (by decide) (by decide) (by decide)⟩),
   (0x1d05, ⟨(.base 5 (.d8 0xd0)), 7, 4, _, (by decide),
      .dword 0x48 (by decide) (by decide) (by decide)⟩),
   (0x1fe9, ⟨(.base 5 (.d8 0xd0)), 7, 4, _, (by decide),
      .dword 0x48 (by decide) (by decide) (by decide)⟩),
   (0x209a, ⟨(.base 5 (.d8 0xd0)), 7, 4, _, (by decide),
      .dword 0x48 (by decide) (by decide) (by decide)⟩),
   (0x20a5, ⟨(.base 5 (.d8 0xd4)), 6, 4, _, (by decide),
      .dword 0x48 (by decide) (by decide) (by decide)⟩),
   (0x20bd, ⟨(.base 5 (.d8 0xd4)), 6, 4, _, (by decide),
      .dword 0x48 (by decide) (by decide) (by decide)⟩)]

def moveMemMovsxd : List Nat := moveMemMovsxdSites.map Prod.fst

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

private theorem checked : moveMemMovsxdSites.all checkSite = true := by
  kernel_rfl

theorem moveMemMovsxd_cert (i : Nat) (h : i ∈ moveMemMovsxd) : CertAt i := by
  unfold moveMemMovsxd at h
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
