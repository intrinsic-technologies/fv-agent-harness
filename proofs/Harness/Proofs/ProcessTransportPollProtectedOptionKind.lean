import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollOptionKind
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

theorem readKind [StackModel σ] (p : At s 0x904) (access : GlobalAccess s) (h : Scan s) :
    ∃ t, (StablePath 0 s t 0x951 ∨ (StablePath 0 s t 0x941 ∧ gpr t 1 = 1) ∨
      StablePath 0 s t 0x91c ∨ StablePath 0 s t 0x939) ∧ Keep s t [1] := by
  let kind := memLoad s.external (gpr s 6 + (gpr s 0 <<< 0) + 0) 8
  obtain ⟨a,pa,ga⟩ := (StablePath.start (top := 0) p).edit (op := op904 p.wide) 0x908 1
    (kind.setWidth 64) (pinned904 p.wide) ⟨p.ip,h.read access 0 1 (by decide)⟩ rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := op908 p.wide) 0x90b
    (pinned908 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op90b p.wide) 0x941 0x90d 4
    (pinned90b p.wide) pb.ip rfl rfl
  have kc : Keep s c [1] := by
    intro r free
    rw [gc,gb,ga,setReg,ite_eq_right (by simpa using free)]
  have f : CoreTransfer.status b = cmpSpec (dword a 1) 1 := sameFlags eb.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF] at pc
  by_cases nop : dword a 1 = 1
  · rw [nop,beq_self_eq_true] at pc
    refine ⟨c,.inr (.inl ⟨pc,?_⟩),kc⟩
    have val : (dword a 1).setWidth 64 = gpr a 1 := by
      rw [dword,ga]
      change ((kind.setWidth 64).setWidth 32).setWidth 64 = kind.setWidth 64
      simp
    rw [gc,gb,← val,nop]
    rfl
  rw [beq_eq_false_iff_ne.mpr nop] at pc
  obtain ⟨d,pd,gd,_⟩ := pc.plain (op := op90d p.wide) 0x910
    (pinned90d p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.branch (op := op910 p.wide) 0x91c 0x912 4
    (pinned910 p.wide) pd.ip rfl rfl
  have ke : Keep s e [1] := fun r free => (congrFun (ge.trans gd) r).trans (kc r free)
  split at pe
  · exact ⟨e,.inr (.inr (.inl pe)),ke⟩
  obtain ⟨v,pv,gv,_⟩ := pe.plain (op := op912 p.wide) 0x914
    (pinned912 p.wide) pe.ip rfl rfl
  obtain ⟨w,pw,gw⟩ := pv.branch (op := op914 p.wide) 0x951 0x916 4
    (pinned914 p.wide) pv.ip rfl rfl
  have kw : Keep s w [1] := fun r free => (congrFun (gw.trans gv) r).trans (ke r free)
  split at pw
  · exact ⟨w,.inl pw,kw⟩
  obtain ⟨x,px,gx⟩ := pw.edit (op := op916 p.wide) 0x91a 1 _
    (pinned916 p.wide) ⟨pw.ip,(h.keep kw).read (access.same pw.mem) 1 1 (by decide)⟩ rfl rfl
  obtain ⟨t,pt,gt,_⟩ := px.plain (op := op91a p.wide) 0x939
    (pinned91a p.wide) px.ip rfl rfl
  refine ⟨t,.inr (.inr (.inr pt)),?_⟩
  intro r free
  rw [gt,gx,setReg,ite_eq_right (by simpa using free)]
  exact kw r free

theorem checkSize (p : At s 0x939) :
    ∃ t, (StablePath 0 s t 0x951 ∨ StablePath 0 s t 0x93e ∧
      2 ≤ ((gpr t 1).setWidth 8).toNat) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (StablePath.start (top := 0) p).plain (op := op939 p.wide) 0x93c
    (pinned939 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op93c p.wide) 0x951 0x93e 2
    (pinned93c p.wide) pa.ip rfl rfl
  have cf : cond a 2 = decide (((gpr s 1).setWidth 8).toNat < 2) := by
    rw [CoreTransfer.cond,condHolds_2]
    exact ea.flags.1
  rw [cf] at pt
  by_cases small : ((gpr s 1).setWidth 8).toNat < 2
  · rw [decide_eq_true small] at pt
    exact ⟨t,.inl pt,gt.trans ga⟩
  rw [decide_eq_false small] at pt
  exact ⟨t,.inr ⟨pt,by rw [gt,ga]; exact Nat.le_of_not_lt small⟩,gt.trans ga⟩

omit [DataModel σ] in
theorem extendSize (p : At s 0x93e) (pos : 2 ≤ ((gpr s 1).setWidth 8).toNat) :
    ∃ t, StablePath 0 s t 0x941 ∧ 1 ≤ (gpr t 1).toNat ∧ (gpr t 1).toNat ≤ 255 ∧ Keep s t [1] := by
  obtain ⟨t,pt,gt⟩ := (StablePath.start (top := 0) p).edit (op := op93e p.wide) 0x941 1
    (((gpr s 1).setWidth 8).setWidth 64) (pinned93e p.wide) p.ip rfl rfl
  have eq : (gpr t 1).toNat = ((gpr s 1).setWidth 8).toNat := by
    rw [gt]
    change (((gpr s 1).setWidth 8).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by have := ((gpr s 1).setWidth 8).isLt; omega)]
  have := ((gpr s 1).setWidth 8).isLt
  refine ⟨t,pt,by omega,by omega,?_⟩
  intro r free
  rw [gt,setReg,ite_eq_right (by simpa using free)]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
