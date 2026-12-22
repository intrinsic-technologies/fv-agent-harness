import Harness.Proofs.ServiceHttpCleanup
import Harness.Proofs.ServiceElfOpsMain
import Harness.Proofs.ServiceMainPort

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
variable [DataModel σ] [StackModel σ] [Separate σ]

abbrev access : Word := 0x100de79a4
abbrev accessSize : Nat := 0x40c

theorem failureErase (p : CleanFrame s 0x4c22) (space : WritableRange s access accessSize)
    (above : access.toNat + accessSize + 16 ≤ (stackPtr s).toNat) :
    ∃ t, Cleaned s t 0x4c33 access accessSize := by
  have h := cleanAt p
  obtain ⟨a,pa,ga⟩ := h.start.edit (op := op4c22 h.wide) 0x4c29 7 access
    (pinned4c22 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op4c29 h.wide) 0x4c2e 6 0x40c
    (pinned4c29 h.wide) pa.ip rfl rfl
  have sp : gpr b 4 = gpr s 4 := by rw [gb,ga]; rfl
  obtain ⟨v,call⟩ := pb.call sp p.bank.room 0x18cc 0x4c33 0xffffcc99
    (pinned4c2e h.wide) rfl rfl (by decide)
  have keep : Kept s b := by
    intro r hr
    have off := (show ∀ r ∈ preserved, r ≠ 6 ∧ r ≠ 7 by decide) r hr
    rw [gb,ga]
    simp only [setReg,off.1,off.2,↓reduceIte]
  exact eraseFrom p pb sp keep (by rw [gb,ga]; rfl) (by rw [gb]; rfl)
    call (by decide) space (by decide) (.inl above)

omit [Separate σ] [StackModel σ] [DataModel σ] in
theorem startFailureWrite (h : At s 0x4c33) :
    ∃ t, Path s t Port.failure.top ∧ Port.failure.ready t ∧ Port.failure.used t = 0 ∧
      gpr t = setReg (setReg (gpr s) 8 0) 7 1 := by
  obtain ⟨a,pa,ga⟩ := h.start.edit (op := op4c33 h.wide) 0x4c36 8 ((dword s 8 ^^^ dword s 8).setWidth 64)
    (pinned4c33 h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op4c36 h.wide) 0x4c3b 7 1
    (pinned4c36 h.wide) pa.ip rfl rfl
  rw [ga,BitVec.xor_self] at gt
  exact ⟨t,pt,by change gpr t 7 = 1; rw [gt]; rfl,by rw [Port.used,dword,gt]; rfl,gt⟩

end JobChannel.HTTPS.Agent.ServiceElf.Code
