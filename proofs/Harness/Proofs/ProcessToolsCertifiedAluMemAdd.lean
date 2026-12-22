import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessToolsOperands
import Harness.Proofs.ProcessSlotReadAlu
import Harness.Proofs.ProcessSlotWriteAluProof

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Broker.Linked.Binary
open ToolsShared ToolsTrace Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def aluMemAdd : List Nat :=
  [0x1166, 0x1182, 0x11e4, 0x1202, 0x124b, 0x125d, 0x1303, 0x1320,
   0x13c3, 0x13e0, 0x1421, 0x143c, 0x14bc, 0x14e1, 0x1510, 0x157f]

private theorem addLoad (i : Nat) (rex : UInt8) (reg : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
    (raw : rawAt i = rex :: 0x03 :: am.modrm reg :: am.tail)
    (op : operandAt i = .data am (movLoadLen am) 8) (flags : liveOut i = 0) :
    CertAt i := by
  apply CertAt.of (forms := ReadAlu.Form) ReadAlu.transport
  intro _ s ip access
  rw [Access, op] at access
  letI : Bindings := Slot3.profile
  rw [raw]
  refine ⟨fun _ => false, ⟨am, movLoadLen am, 8, _,
    .add_r64_m64 rex hr reg am hv hx hb, ?_, ?_⟩, ?_⟩
  · refine DataLoadPre.mk (s := s) (len := 8)
      (addr := fun u => am.addr u (offsetBy s.RIP (movLoadLen am))) rfl ?_
    rw [ip]
    exact AccessibleBytes.read access
  · intro _ bit
    contradiction
  · simp [flags]

private theorem addStore (i : Nat) (rex : UInt8) (reg : BitVec 3) (am : AddrMode)
    (hr : RexWPrefix rex.toBitVec) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
    (raw : rawAt i = rex :: 0x01 :: am.modrm reg :: am.tail)
    (op : operandAt i = .data am (3 + am.tail.length) 8) (flags : liveOut i = 0) :
    CertAt i := by
  apply CertAt.of (forms := writeAluForm) writeAluTransport
  intro _ s ip access
  rw [Access, op] at access
  letI : Bindings := Slot3.profile
  refine ⟨fun _ => false, ⟨.add reg, rex, am, hr, hv, hx, hb, raw, ?_, ?_⟩, ?_⟩
  · refine DataRmwPre.mk (s := s) (len := 8)
      (addr := fun u => am.addr u (offsetBy s.RIP (3 + am.tail.length))) rfl ?_ ?_
    · rw [ip]
      exact AccessibleBytes.write access
    · rw [ip]
      exact (AccessibleBytes.write access).mem
  · intro _ bit
    contradiction
  · simp [flags]

theorem aluMemAdd_cert (i : Nat) (h : i ∈ aluMemAdd) : CertAt i := by
  simp only [aluMemAdd, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact addLoad 0x1166 0x48 0 (.base 7 .none)
      (by decide) (by decide) (by decide) (by decide) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  · exact addStore 0x1182 0x48 2 (.base 7 (.d8 0x8))
      (by decide) (by decide) (by decide) (by decide) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  · exact addLoad 0x11e4 0x48 0 (.base 7 .none)
      (by decide) (by decide) (by decide) (by decide) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  · exact addStore 0x1202 0x4c 0 (.base 7 (.d8 0x8))
      (by decide) (by decide) (by decide) (by decide) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  · exact addLoad 0x124b 0x48 0 (.base 7 .none)
      (by decide) (by decide) (by decide) (by decide) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  · exact addStore 0x125d 0x48 1 (.base 7 (.d8 0x8))
      (by decide) (by decide) (by decide) (by decide) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  · exact addLoad 0x1303 0x48 0 (.base 7 .none)
      (by decide) (by decide) (by decide) (by decide) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  · exact addStore 0x1320 0x4c 0 (.base 7 (.d8 0x8))
      (by decide) (by decide) (by decide) (by decide) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  · exact addLoad 0x13c3 0x48 0 (.base 7 .none)
      (by decide) (by decide) (by decide) (by decide) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  · exact addStore 0x13e0 0x4c 1 (.base 7 (.d8 0x8))
      (by decide) (by decide) (by decide) (by decide) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  · exact addLoad 0x1421 0x48 0 (.base 7 .none)
      (by decide) (by decide) (by decide) (by decide) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  · exact addLoad 0x143c 0x4c 0 (.base 7 (.d8 0x8))
      (by decide) (by decide) (by decide) (by decide) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  · exact addLoad 0x14bc 0x4c 0 (.base 7 .none)
      (by decide) (by decide) (by decide) (by decide) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  · exact addStore 0x14e1 0x4c 2 (.base 7 (.d8 0x8))
      (by decide) (by decide) (by decide) (by decide) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  · exact addStore 0x1510 0x4c 3 (.base 7 (.d8 0x8))
      (by decide) (by decide) (by decide) (by decide) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  · exact addLoad 0x157f 0x48 1 (.base 7 .none)
      (by decide) (by decide) (by decide) (by decide) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

end JobChannel.HTTPS.Agent.ProcessTools.Certified
