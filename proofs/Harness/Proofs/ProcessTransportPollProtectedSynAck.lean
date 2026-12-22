import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollSynAck
import Harness.Proofs.HighMainCertPath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

theorem synAck (p : At s 0x8de) (access : GlobalAccess s) :
    ∃ t, (StablePath 0 s t 0x9b1 ∨ StablePath 0 s t 0x8f9 ∧
      dword t 7 = memLoad s.external Global.iss 32 + 1) ∧ Keep s t [0,1] := by
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) p).edit (op := op8de p.wide) 0x8e0 1 _
    (pinned8de p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,_⟩ := pa.plain (op := op8e0 p.wide) 0x8e3
    (pinned8e0 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op8e3 p.wide) 0x9b1 0x8e9 5
    (pinned8e3 p.wide) pb.ip rfl rfl
  have kc : Keep s c [0,1] := by
    intro r free
    have ne : r ≠ 1 := by intro eq; subst r; exact free (by decide)
    rw [gc,gb,ga,setReg,ite_eq_right ne]
  split at pc
  · exact ⟨c,.inl pc,kc⟩
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op8e9 p.wide) 0x8ef 0
    ((memLoad c.external Global.iss 32).setWidth 64)
    (pinned8e9 p.wide) ⟨pc.ip,(access.same pc.mem).read (x := Global.iss) (by decide)⟩ rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op8ef p.wide) 0x8f1 0
    ((dword d 0 + 1).setWidth 64) (pinned8ef p.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf,ef⟩ := pe.plain (op := op8f1 p.wide) 0x8f3
    (pinned8f1 p.wide) pe.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pf.branch (op := op8f3 p.wide) 0x9b1 0x8f9 5
    (pinned8f3 p.wide) pf.ip rfl rfl
  have kt : Keep s t [0,1] := by
    intro r free
    have ne : r ≠ 0 := by intro eq; subst r; exact free (by decide)
    rw [gt,gf,ge,gd]
    simp only [setReg,ne,ite_false]
    exact kc r free
  have flags : CoreTransfer.status f = cmpSpec (dword e 7) (dword e 0) := sameFlags ef.flags
  rw [CoreTransfer.cond,condHolds_5,flags,cmpSpec_ZF] at pt
  by_cases matchAck : dword e 7 = dword e 0
  · rw [matchAck,beq_self_eq_true] at pt
    have init : dword d 0 = memLoad s.external Global.iss 32 := by
      rw [dword,gd,pc.mem]
      change ((memLoad s.external Global.iss 32).setWidth 64).setWidth 32 = _
      simp
    have arg : dword t 7 = dword e 7 := by rw [dword,gt,gf]; rfl
    refine ⟨t,.inr ⟨pt,?_⟩,kt⟩
    rw [arg,matchAck,dword,ge,init]
    change ((memLoad s.external Global.iss 32 + 1).setWidth 64).setWidth 32 = _
    simp
  · rw [beq_eq_false_iff_ne.mpr matchAck] at pt
    exact ⟨t,.inl pt,kt⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
