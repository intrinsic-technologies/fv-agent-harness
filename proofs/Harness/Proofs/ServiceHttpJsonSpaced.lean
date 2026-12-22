import Harness.Proofs.ServiceHttpInline

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.Inline.JsonSpaced
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Harness (literal)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ToolsArgs (CStringAt)
open Ulib (cByte cMove cNext byteEq)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s : X86.State σ} {x : UInt8} {xs ys : Bytes}

variable [DataModel σ]

theorem endTest (h : At s 0x1f4b) (rhs : CStringAt s (gpr s 1) ys) :
    ∃ t, Path s t (if equal [] ys then 0x202f else 0x1f54) ∧ Keep s t [0,1,2,6] := by
  obtain ⟨a,pa,ga,e⟩ := h.start.plain (op := op1f4b h.wide) 0x1f4e
    (pinned1f4b h.wide) ⟨h.ip,(cByte rhs).1⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1f4e h.wide) 0x202f 0x1f54 4
    (pinned1f4e h.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (memLoad s.external (gpr s 1+0) 8) 0 :=
    sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,(cByte rhs).2,byteEq] at pt
  simp only [decide_eq_true_eq,nilTest rhs] at pt
  exact ⟨t,pt,fun j _ => congrFun (gt.trans ga) j⟩

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu.Inline.JsonSpaced
