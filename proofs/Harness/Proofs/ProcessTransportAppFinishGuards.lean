import Harness.Proofs.ProcessTransportAppFinishPath

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n m t : Nat} {cfg : FilterConfig} {z : Socket}
    {s u v : Slot.CPU} {vs : List Word}

theorem startedTest (p : Point s 0x181f n vs) :
    ∃ t, Point t (if (!(memLoad s.external startedAddr 8 == 1)) then 0x18cb else 0x182c) n vs ∧
      Guard s t ∧ gpr t = gpr s ∧ t.external = s.external := by
  obtain ⟨a,pa,ga,e⟩ := (Route.start p.here).plain (op := op181f p.wide) 0x1826
    (pinned181f p.wide) ⟨p.rip,p.acc.start⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := AppFinish.branch pa (op := op1826 p.wide) 0x18cb 0x182c 5
    (pinned1826 p.wide) pa.ip rfl rfl
  have flag : cond a 5 = (!(memLoad s.external startedAddr 8 == 1)) := by
    have f : CoreTransfer.status a = cmpSpec (memLoad s.external startedAddr 8) 1 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]
  rw [flag] at pt
  have same := gt.trans ga
  exact ⟨t,p.after (.same pt.mem) pt.ready pt.ip (congrFun same 4),pt.guard,same,pt.mem⟩

theorem verifiedTest (p : Point s 0x1832 n vs) :
    ∃ t, Point t (if (!(memLoad s.external verifiedAddr 8 == 1)) then 0x1863 else 0x183b) n vs ∧
      Guard s t ∧ gpr t = gpr s ∧ t.external = s.external := by
  obtain ⟨a,pa,ga,e⟩ := (Route.start p.here).plain (op := op1832 p.wide) 0x1839
    (pinned1832 p.wide) ⟨p.rip,p.acc.verified⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := AppFinish.branch pa (op := op1839 p.wide) 0x1863 0x183b 5
    (pinned1839 p.wide) pa.ip rfl rfl
  have flag : cond a 5 = (!(memLoad s.external verifiedAddr 8 == 1)) := by
    have f : CoreTransfer.status a = cmpSpec (memLoad s.external verifiedAddr 8) 1 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]
  rw [flag] at pt
  have same := gt.trans ga
  exact ⟨t,p.after (.same pt.mem) pt.ready pt.ip (congrFun same 4),pt.guard,same,pt.mem⟩

theorem connectedTest (p : Point s 0x186a n vs) :
    ∃ t, Point t (if (!(memLoad s.external connectedAddr 8 == 1)) then 0x1878 else 0x1873) n vs ∧
      Guard s t ∧ gpr t = gpr s ∧ t.external = s.external := by
  obtain ⟨a,pa,ga,e⟩ := (Route.start p.here).plain (op := op186a p.wide) 0x1871
    (pinned186a p.wide) ⟨p.rip,p.acc.connected⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := AppFinish.branch pa (op := op1871 p.wide) 0x1878 0x1873 5
    (pinned1871 p.wide) pa.ip rfl rfl
  have flag : cond a 5 = (!(memLoad s.external connectedAddr 8 == 1)) := by
    have f : CoreTransfer.status a = cmpSpec (memLoad s.external connectedAddr 8) 1 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]
  rw [flag] at pt
  have same := gt.trans ga
  exact ⟨t,p.after (.same pt.mem) pt.ready pt.ip (congrFun same 4),pt.guard,same,pt.mem⟩

theorem nowTest (p : Point s 0x1840 n vs) :
    ∃ t, Point t (if (gpr s 0 == 0) then 0x1863 else 0x1845) n vs ∧
      Guard s t ∧ gpr t = gpr s ∧ t.external = s.external := by
  obtain ⟨a,pa,ga,e⟩ := (Route.start p.here).plain (op := op1840 p.wide) 0x1843
    (pinned1840 p.wide) p.rip rfl rfl
  obtain ⟨t,pt,gt⟩ := AppFinish.branch pa (op := op1843 p.wide) 0x1863 0x1845 4
    (pinned1843 p.wide) pa.ip rfl rfl
  have flag : cond a 4 = (gpr s 0 == 0) := by
    have z : (CoreTransfer.status a).ZF = ((gpr s 0 &&& gpr s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]
  rw [flag] at pt
  have same := gt.trans ga
  exact ⟨t,p.after (.same pt.mem) pt.ready pt.ip (congrFun same 4),pt.guard,same,pt.mem⟩

theorem deadlineTest (p : Point s 0x1845 n vs) :
    ∃ t, Point t (if (!decide ((gpr s 0).toNat < (memLoad s.external deadlineAddr 64).toNat)) then 0x1863 else 0x184e) n vs ∧
      Guard s t ∧ gpr t = gpr s ∧ t.external = s.external := by
  obtain ⟨a,pa,ga,e⟩ := (Route.start p.here).plain (op := op1845 p.wide) 0x184c
    (pinned1845 p.wide) ⟨p.rip,p.acc.deadline⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := AppFinish.branch pa (op := op184c p.wide) 0x1863 0x184e 3
    (pinned184c p.wide) pa.ip rfl rfl
  have flag : cond a 3 = (!decide ((gpr s 0).toNat < (memLoad s.external deadlineAddr 64).toNat)) := by
    have f : CoreTransfer.status a = cmpSpec (gpr s 0) (memLoad s.external deadlineAddr 64) :=
      sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]
  rw [flag] at pt
  have same := gt.trans ga
  exact ⟨t,p.after (.same pt.mem) pt.ready pt.ip (congrFun same 4),pt.guard,same,pt.mem⟩

theorem finishByTest (p : Point s 0x184e n vs) :
    ∃ t, Point t (if (!decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat)) then 0x1863 else 0x1857) n vs ∧
      Guard s t ∧ gpr t = gpr s ∧ t.external = s.external := by
  obtain ⟨a,pa,ga,e⟩ := (Route.start p.here).plain (op := op184e p.wide) 0x1855
    (pinned184e p.wide) ⟨p.rip,p.acc.finishBy⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := AppFinish.branch pa (op := op1855 p.wide) 0x1863 0x1857 3
    (pinned1855 p.wide) pa.ip rfl rfl
  have flag : cond a 3 = (!decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat)) := by
    have f : CoreTransfer.status a = cmpSpec (gpr s 0) (memLoad s.external finishByAddr 64) :=
      sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF]
  rw [flag] at pt
  have same := gt.trans ga
  exact ⟨t,p.after (.same pt.mem) pt.ready pt.ip (congrFun same 4),pt.guard,same,pt.mem⟩

theorem clearVerified (p : Point s 0x1863 n vs) :
    ∃ t, Point t 0x186a n vs ∧ Segment s t ∧ gpr t = gpr s ∧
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
  have path := AppFinish.single p.here (op1863 p.wide) ⟨p.rip,w⟩ (pinned1863 p.wide)
    step put.rip (.flag put.change (.inl rfl))
  have d := Delta.flag put.change (.inl rfl) p.top
  exact ⟨t,p.after d put.ready put.rip (congrFun put.regs 4),path,put.regs,put.read,put.change⟩

theorem clearConnected (p : Point s 0x187a n vs) (zero : gpr s 3 = 0) :
    ∃ t, Point t 0x1880 n vs ∧ Segment s t ∧ gpr t = gpr s ∧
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
  have path := AppFinish.single p.here (op187a p.wide) ⟨p.rip,w⟩ (pinned187a p.wide)
    step put.rip (.flag put.change (.inr (.inl rfl)))
  have d := Delta.flag put.change (.inr (.inl rfl)) p.top
  exact ⟨t,p.after d put.ready put.rip (congrFun put.regs 4),path,put.regs,put.read,put.change⟩

theorem clearStarted (p : Point s 0x18bf n vs) (zero : gpr s 3 = 0) :
    ∃ t, Point t 0x18c5 n vs ∧ Segment s t ∧ gpr t = gpr s ∧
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
  have path := AppFinish.single p.here (op18bf p.wide) ⟨p.rip,w⟩ (pinned18bf p.wide)
    step put.rip (.flag put.change (.inr (.inr rfl)))
  have d := Delta.flag put.change (.inr (.inr rfl)) p.top
  exact ⟨t,p.after d put.ready put.rip (congrFun put.regs 4),path,put.regs,put.read,put.change⟩

theorem chooseClose (p : Point s 0x1863 n vs) :
    ∃ u, Point u (if memLoad s.external connectedAddr 8 = 1 then 0x1873 else 0x1878) n vs ∧
      Segment s u ∧ gpr u = gpr s ∧ PhysicalMemory.read u.external verifiedAddr = some 0 ∧
      Binary.Change s u verifiedAddr.toNat (verifiedAddr.toNat+1) := by
  obtain ⟨a,pa,wa,ga,va,da⟩ := clearVerified p
  obtain ⟨u,pu,wu,gu,mem⟩ := connectedTest pa
  have same : memLoad a.external connectedAddr 8 = memLoad s.external connectedAddr 8 := by
    apply memLoad_congr
    intro i hi
    obtain rfl : i = 0 := by omega
    unfold memByte
    rw [da.other _ (by decide)]
  refine ⟨u,?_,wa.join wu.path,gu.trans ga,by rw [mem]; exact va,da.then (.still mem)⟩
  rw [same] at pu
  by_cases one : memLoad s.external connectedAddr 8 = 1
  · simpa [one] using pu
  · simpa [one] using pu

theorem afterClose (p : Point s 0x1878 n vs) :
    ∃ u, Point u 0x1880 n vs ∧ Segment s u ∧ stackPtr u = stackPtr s ∧ gpr u 3 = 0 ∧
      (∀ j ∈ preserved, j ≠ 3 → gpr u j = gpr s j) ∧
      PhysicalMemory.read u.external connectedAddr = some 0 ∧
      Binary.Change s u connectedAddr.toNat (connectedAddr.toNat+1) := by
  obtain ⟨a,pa,ga⟩ := (Route.start p.here).edit (op := op1878 p.wide) 0x187a 3
    ((dword s 3 ^^^ dword s 3).setWidth 64) (pinned1878 p.wide) p.rip rfl rfl
  have sp : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [ga]; rfl
  have zero : gpr a 3 = 0 := by rw [ga,BitVec.xor_self]; rfl
  obtain ⟨u,pu,wu,gu,cu,du⟩ := clearConnected (p.after (.same pa.mem) pa.ready pa.ip sp) zero
  refine ⟨u,pu,pa.steps.join wu,(congrFun gu 4).trans sp,(congrFun gu 3).trans zero,?_,cu,
    (Binary.Change.still pa.mem).then du⟩
  intro j _ ne
  rw [gu,ga,setReg,ite_eq_right ne]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
