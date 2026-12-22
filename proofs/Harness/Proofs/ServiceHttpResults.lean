import Harness.Proofs.ServiceHttpCleanup

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {i : Nat}

theorem beginResult (h : At s 0x1b00) :
    ∃ t, Path s t (if dword s 0 = 0 then 0x1b5f else 0x1b04) ∧
        gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := h.start.plain (op := op1b00 h.wide) 0x1b02
    (pinned1b00 h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1b02 h.wide) 0x1b5f 0x1b04 4
    (pinned1b02 h.wide) pa.ip rfl rfl
  have zf : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
  simp only [CoreTransfer.cond,condHolds_4,zf,BitVec.and_self,beq_iff_eq] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem headerResult (h : At s 0x1bbb) :
    ∃ t, Path s t (if dword s 0 = 0 then 0x1b5f else 0x1bbf) ∧
        gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := h.start.plain (op := op1bbb h.wide) 0x1bbd
    (pinned1bbb h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1bbd h.wide) 0x1b5f 0x1bbf 4
    (pinned1bbd h.wide) pa.ip rfl rfl
  have zf : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
  simp only [CoreTransfer.cond,condHolds_4,zf,BitVec.and_self,beq_iff_eq] at pt
  exact ⟨t,pt,gt.trans ga⟩

theorem bodyResult (h : At s 0x1bca) :
    ∃ t, Path s t (if dword s 0 = 0 then 0x1b5f else 0x1bce) ∧
        gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := h.start.plain (op := op1bca h.wide) 0x1bcc
    (pinned1bca h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1bcc h.wide) 0x1b5f 0x1bce 4
    (pinned1bcc h.wide) pa.ip rfl rfl
  have zf : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
  simp only [CoreTransfer.cond,condHolds_4,zf,BitVec.and_self,beq_iff_eq] at pt
  exact ⟨t,pt,gt.trans ga⟩

def overflowWord (s : X86.State σ) := memLoad s.external (gpr s 13 + 24) 32

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
