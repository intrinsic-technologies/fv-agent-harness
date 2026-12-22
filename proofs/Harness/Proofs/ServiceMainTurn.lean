import Harness.Proofs.ServiceMainLimits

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
variable [DataModel σ]

def turns (s : X86.State σ) := memLoad s.external (gpr s 5 + (-72#64)) 64

theorem finished (h : At s 0x4ba2) (r : DataReadable s (gpr s 5 + (-72#64)) 8) :
    ∃ t, Path s t (if dword s 0 = 0 then 0x4baa else 0x4c0a) ∧
      gpr t = setReg (gpr s) 10 (turns s) := by
  obtain ⟨a,pa,ga,f⟩ := h.start.plain (op := op4ba2 h.wide) 0x4ba4
    (pinned4ba2 h.wide) h.ip rfl rfl
  have rd : DataReadable a (gpr a 5 + (-72#64)) 8 := by rw [ga]; exact r.of_external_eq pa.mem
  obtain ⟨b,pb,gb,g⟩ := editFlags pa (op := op4ba4 h.wide) 0x4ba8 10
    (turns a) (pinned4ba4 h.wide) ⟨pa.ip,rd⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op4ba8 h.wide) 0x4c0a 0x4baa 5
    (pinned4ba8 h.wide) pb.ip rfl rfl
  have flags : CoreTransfer.status b = CoreTransfer.status a :=
    g.agrees.agree .flags (by change _ ∉ [Component.reg 10,.rip]; decide) rfl
  have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := f.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_5,flags,z,BitVec.and_self] at pt
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,ite_not] at pt
  have same : turns a = turns s := by rw [turns,turns,pa.mem,ga]
  exact ⟨t,pt,by rw [gt,gb,same,ga]⟩

end JobChannel.HTTPS.Agent.ServiceElf.Code
