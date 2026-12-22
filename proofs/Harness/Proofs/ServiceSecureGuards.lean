import Harness.Proofs.ServiceSecureFree

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

variable [Separate σ]

theorem startedTest (p : Point s 0x181f n vs) :
    ∃ t, Point t (if (!(memLoad s.external startedAddr 8 == 1)) then 0x18cb else 0x182c) n vs ∧
      Stable env s t ∧ gpr t = gpr s ∧ t.external = s.external := by
  obtain ⟨a,pa,ga,e⟩ := p.here.start.plain (op := op181f p.wide) 0x1826
    (pinned181f p.wide) ⟨p.rip,p.acc.start⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1826 p.wide) 0x18cb 0x182c 5
    (pinned1826 p.wide) pa.ip rfl rfl
  have flag : cond a 5 = (!(memLoad s.external startedAddr 8 == 1)) := by
    have f : CoreTransfer.status a = cmpSpec (memLoad s.external startedAddr 8) 1 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]
  rw [flag] at pt
  have same := gt.trans ga
  have h := afterPath (env := env) p pt (congrFun same 4) (fun r _ => congrFun same r)
  exact ⟨t,h.1,h.2,same,pt.mem⟩

theorem verifiedTest (p : Point s 0x1832 n vs) :
    ∃ t, Point t (if (!(memLoad s.external verifiedAddr 8 == 1)) then 0x1863 else 0x183b) n vs ∧
      Stable env s t ∧ gpr t = gpr s ∧ t.external = s.external := by
  obtain ⟨a,pa,ga,e⟩ := p.here.start.plain (op := op1832 p.wide) 0x1839
    (pinned1832 p.wide) ⟨p.rip,p.acc.verified⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1839 p.wide) 0x1863 0x183b 5
    (pinned1839 p.wide) pa.ip rfl rfl
  have flag : cond a 5 = (!(memLoad s.external verifiedAddr 8 == 1)) := by
    have f : CoreTransfer.status a = cmpSpec (memLoad s.external verifiedAddr 8) 1 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]
  rw [flag] at pt
  have same := gt.trans ga
  have h := afterPath (env := env) p pt (congrFun same 4) (fun r _ => congrFun same r)
  exact ⟨t,h.1,h.2,same,pt.mem⟩

theorem connectedTest (p : Point s 0x186a n vs) :
    ∃ t, Point t (if (!(memLoad s.external connectedAddr 8 == 1)) then 0x1878 else 0x1873) n vs ∧
      Stable env s t ∧ gpr t = gpr s ∧ t.external = s.external := by
  obtain ⟨a,pa,ga,e⟩ := p.here.start.plain (op := op186a p.wide) 0x1871
    (pinned186a p.wide) ⟨p.rip,p.acc.connected⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1871 p.wide) 0x1878 0x1873 5
    (pinned1871 p.wide) pa.ip rfl rfl
  have flag : cond a 5 = (!(memLoad s.external connectedAddr 8 == 1)) := by
    have f : CoreTransfer.status a = cmpSpec (memLoad s.external connectedAddr 8) 1 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]
  rw [flag] at pt
  have same := gt.trans ga
  have h := afterPath (env := env) p pt (congrFun same 4) (fun r _ => congrFun same r)
  exact ⟨t,h.1,h.2,same,pt.mem⟩

theorem nowTest (p : Point s 0x1840 n vs) :
    ∃ t, Point t (if (gpr s 0 == 0) then 0x1863 else 0x1845) n vs ∧
      Stable env s t ∧ gpr t = gpr s ∧ t.external = s.external := by
  obtain ⟨a,pa,ga,e⟩ := p.here.start.plain (op := op1840 p.wide) 0x1843
    (pinned1840 p.wide) p.rip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1843 p.wide) 0x1863 0x1845 4
    (pinned1843 p.wide) pa.ip rfl rfl
  have flag : cond a 4 = (gpr s 0 == 0) := by
    have z : (CoreTransfer.status a).ZF = ((gpr s 0 &&& gpr s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]
  rw [flag] at pt
  have same := gt.trans ga
  have h := afterPath (env := env) p pt (congrFun same 4) (fun r _ => congrFun same r)
  exact ⟨t,h.1,h.2,same,pt.mem⟩

theorem deadlineTest (p : Point s 0x1845 n vs) :
    ∃ t, Point t (if (!decide ((gpr s 0).toNat < (memLoad s.external deadlineAddr 64).toNat)) then 0x1863 else 0x184e) n vs ∧
      Stable env s t ∧ gpr t = gpr s ∧ t.external = s.external := by
  obtain ⟨a,pa,ga,e⟩ := p.here.start.plain (op := op1845 p.wide) 0x184c
    (pinned1845 p.wide) ⟨p.rip,p.acc.deadline⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op184c p.wide) 0x1863 0x184e 3
    (pinned184c p.wide) pa.ip rfl rfl
  have flag : cond a 3 = (!decide ((gpr s 0).toNat < (memLoad s.external deadlineAddr 64).toNat)) := by
    have f : CoreTransfer.status a = cmpSpec (gpr s 0) (memLoad s.external deadlineAddr 64) :=
      sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]
  rw [flag] at pt
  have same := gt.trans ga
  have h := afterPath (env := env) p pt (congrFun same 4) (fun r _ => congrFun same r)
  exact ⟨t,h.1,h.2,same,pt.mem⟩

theorem finishByTest (p : Point s 0x184e n vs) :
    ∃ t, Point t (if (!decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat)) then 0x1863 else 0x1857) n vs ∧
      Stable env s t ∧ gpr t = gpr s ∧ t.external = s.external := by
  obtain ⟨a,pa,ga,e⟩ := p.here.start.plain (op := op184e p.wide) 0x1855
    (pinned184e p.wide) ⟨p.rip,p.acc.finishBy⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op1855 p.wide) 0x1863 0x1857 3
    (pinned1855 p.wide) pa.ip rfl rfl
  have flag : cond a 3 = (!decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat)) := by
    have f : CoreTransfer.status a = cmpSpec (gpr s 0) (memLoad s.external finishByAddr 64) :=
      sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]
  rw [flag] at pt
  have same := gt.trans ga
  have h := afterPath (env := env) p pt (congrFun same 4) (fun r _ => congrFun same r)
  exact ⟨t,h.1,h.2,same,pt.mem⟩

theorem clearVerified (p : Point s 0x1863 n vs) :
    ∃ t, Point t 0x186a n vs ∧ Span env s t ∧ gpr t = gpr s ∧
      PhysicalMemory.read t.external verifiedAddr = some 0 ∧
      Binary.Change s t verifiedAddr.toNat (verifiedAddr.toNat+1) := by
  have w := p.acc.writeVerified
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op1863 p.wide) (pinned1863 p.wide)
    p.mapped p.ready ⟨p.rip,w⟩
  have wr : ((op1863 p.wide).effect s).writes = [⟨.mem verifiedAddr,(0 : BitVec 8)⟩] := rfl
  rw [wr] at m
  have mem : t.external = memStore s.external verifiedAddr (0#8) := by
    change t.external = memStore s.external verifiedAddr (0 : BitVec 8) at m
    exact m
  have put : PutByte s t 0x186a verifiedAddr 0 := by
    refine ⟨step,r,e.rip,funext fun j => ?_,mem,w⟩
    exact e.agrees.agree (.reg j) (by
      cases fl : ((op1863 p.wide).effect s).flags <;> simp [Effect.components,wr,fl]) rfl
  obtain ⟨q,run,regs,z⟩ := p.clear (env := env) put (.inl rfl)
  exact ⟨t,q,run,regs,z,put.change⟩

theorem clearConnected (p : Point s 0x187a n vs) (zero : gpr s 3 = 0) :
    ∃ t, Point t 0x1880 n vs ∧ Span env s t ∧ gpr t = gpr s ∧
      PhysicalMemory.read t.external connectedAddr = some 0 ∧
      Binary.Change s t connectedAddr.toNat (connectedAddr.toNat+1) := by
  have w := p.acc.writeConnected
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op187a p.wide) (pinned187a p.wide)
    p.mapped p.ready ⟨p.rip,w⟩
  have wr : ((op187a p.wide).effect s).writes = [⟨.mem connectedAddr,(octet s 3 : BitVec 8)⟩] := rfl
  rw [wr] at m
  have mem : t.external = memStore s.external connectedAddr (0#8) := by
    rw [octet,zero] at m
    exact m
  have put : PutByte s t 0x1880 connectedAddr 0 := by
    refine ⟨step,r,e.rip,funext fun j => ?_,mem,w⟩
    exact e.agrees.agree (.reg j) (by
      cases fl : ((op187a p.wide).effect s).flags <;> simp [Effect.components,wr,fl]) rfl
  obtain ⟨q,run,regs,z⟩ := p.clear (env := env) put (.inr (.inl rfl))
  exact ⟨t,q,run,regs,z,put.change⟩

theorem clearStarted (p : Point s 0x18bf n vs) (zero : gpr s 3 = 0) :
    ∃ t, Point t 0x18c5 n vs ∧ Span env s t ∧ gpr t = gpr s ∧
      PhysicalMemory.read t.external startedAddr = some 0 ∧
      Binary.Change s t startedAddr.toNat (startedAddr.toNat+1) := by
  have w := p.acc.writeStarted
  obtain ⟨t,step,r,e,m⟩ := Ops.advance (i := op18bf p.wide) (pinned18bf p.wide)
    p.mapped p.ready ⟨p.rip,w⟩
  have wr : ((op18bf p.wide).effect s).writes = [⟨.mem startedAddr,(octet s 3 : BitVec 8)⟩] := rfl
  rw [wr] at m
  have mem : t.external = memStore s.external startedAddr (0#8) := by
    rw [octet,zero] at m
    exact m
  have put : PutByte s t 0x18c5 startedAddr 0 := by
    refine ⟨step,r,e.rip,funext fun j => ?_,mem,w⟩
    exact e.agrees.agree (.reg j) (by
      cases fl : ((op18bf p.wide).effect s).flags <;> simp [Effect.components,wr,fl]) rfl
  obtain ⟨q,run,regs,z⟩ := p.clear (env := env) put (.inr (.inr rfl))
  exact ⟨t,q,run,regs,z,put.change⟩

end JobChannel.HTTPS.Agent.ServiceElf.Secure
