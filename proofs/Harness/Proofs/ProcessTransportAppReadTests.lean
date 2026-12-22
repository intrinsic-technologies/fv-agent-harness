import Harness.Proofs.ProcessTransportAppReadRoute
import Harness.Proofs.ProcessAppSendPath

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s t u root : Slot.CPU} {n i j : Nat} {vs : List Word}

theorem testTime (p : Point s 0x17b0 n vs) :
    ∃ t, AppSend.Path s t (if timely s then 0x17c7 else 0x1812) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (AppSend.Path.start p.here).plain (op := op17b0 p.wide) 0x17b3
    (pinned17b0 p.wide) p.rip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op17b3 p.wide) 0x1812 0x17b5 4
    (pinned17b3 p.wide) pa.ip rfl rfl
  have fa : cond a 4 = (gpr s 0 == 0) := by
    have z : (CoreTransfer.status a).ZF = ((gpr s 0 &&& gpr s 0) == 0) := ea.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]
  rw [fa] at pb
  have unfoldTime : timely s = ((!(gpr s 0 == 0)) &&
      decide ((gpr s 0).toNat < (memLoad s.external deadlineAddr 64).toNat) &&
      decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat)) := rfl
  rw [unfoldTime]
  cases zero : (gpr s 0 == 0) with
  | true => rw [zero] at pb; exact ⟨b,pb,gb.trans ga⟩
  | false =>
    rw [zero] at pb
    obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := op17b5 p.wide) 0x17bc
      (pinned17b5 p.wide) ⟨pb.ip,p.acc.deadline.of_external_eq pb.mem⟩ rfl rfl
    obtain ⟨d,pd,gd⟩ := pc.branch (op := op17bc p.wide) 0x1812 0x17be 3
      (pinned17bc p.wide) pc.ip rfl rfl
    have fc : cond c 3 = !decide ((gpr s 0).toNat < (memLoad s.external deadlineAddr 64).toNat) := by
      have f : CoreTransfer.status c = cmpSpec (gpr b 0) (memLoad b.external deadlineAddr 64) :=
        sameFlags ec.flags
      rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF,pb.mem,gb,ga]
    rw [fc] at pd
    have same := gd.trans (gc.trans (gb.trans ga))
    cases first : decide ((gpr s 0).toNat < (memLoad s.external deadlineAddr 64).toNat) with
    | false => rw [first] at pd; exact ⟨d,pd,same⟩
    | true =>
      rw [first] at pd
      obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := op17be p.wide) 0x17c5
        (pinned17be p.wide) ⟨pd.ip,p.acc.finishBy.of_external_eq pd.mem⟩ rfl rfl
      obtain ⟨t,pt,gt⟩ := pe.branch (op := op17c5 p.wide) 0x1812 0x17c7 3
        (pinned17c5 p.wide) pe.ip rfl rfl
      have fe : cond e 3 = !decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat) := by
        have f : CoreTransfer.status e = cmpSpec (gpr d 0) (memLoad d.external finishByAddr 64) :=
          sameFlags ee.flags
        rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF,pd.mem,same]
      rw [fe] at pt
      cases second : decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat) <;>
        rw [second] at pt <;> exact ⟨t,pt,gt.trans (ge.trans same)⟩

theorem checkCount (p : At s 0x17d9) (limit : gpr s 14 = 16384) :
    (∃ t, AppSend.Path s t 0x1812 ∧ Keep s t [0,15] ∧ ¬countOK (dword s 0)) ∨
    (∃ t, AppSend.Path s t 0x17e7 ∧ Keep s t [0,15] ∧ countOK (dword s 0) ∧
      gpr t 15 = (dword s 0).setWidth 64) := by
  obtain ⟨a,pa,ga,ea⟩ := (AppSend.Path.start p).plain (op := op17d9 p.wide) 0x17db
    (pinned17d9 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op17db p.wide) 0x1812 0x17dd 14
    (pinned17db p.wide) pa.ip rfl rfl
  have f : cond a 14 = decide ((dword s 0).toInt ≤ 0) := by
    have z : (CoreTransfer.status a).ZF = ((dword s 0 &&& dword s 0) == 0) := ea.flags.2.2.2.1
    have sign : (CoreTransfer.status a).SF = (dword s 0 &&& dword s 0).msb := ea.flags.2.2.2.2.1
    have ov : (CoreTransfer.status a).OF = false := ea.flags.2.2.2.2.2
    rw [CoreTransfer.cond,condHolds_14,z,sign,ov,BitVec.and_self,wordNonpositive]
  rw [f] at pb
  by_cases pos : 0 < (dword s 0).toInt
  case neg =>
    rw [decide_eq_true (by omega)] at pb
    exact .inl ⟨b,pb,fun j _ => congrFun (gb.trans ga) j,fun bad => pos bad.1⟩
  rw [decide_eq_false (by omega)] at pb
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op17dd p.wide) 0x17e0 15
    ((dword b 0).setWidth 64) (pinned17dd p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op17e0 p.wide) 0x17e2 0
    ((dword c 0).setWidth 64) (pinned17e0 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := op17e2 p.wide) 0x17e5
    (pinned17e2 p.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.branch (op := op17e5 p.wide) 0x1812 0x17e7 7
    (pinned17e5 p.wide) pe.ip rfl rfl
  have kept : Keep s t [0,15] := by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    rw [gt,ge,gd,gc,gb,ga,setReg,ite_eq_right hj.1,setReg,ite_eq_right hj.2]
  have count : (gpr d 0).toNat = (dword s 0).toNat := by
    rw [gd,dword,gc,gb,ga]
    exact BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)
  have test : cond e 7 = !decide ((dword s 0).toNat ≤ 16384) := by
    have fe : CoreTransfer.status e = cmpSpec (gpr d 0) (gpr d 14) := sameFlags ee.flags
    have same : gpr d 14 = gpr s 14 := by rw [gd,gc,gb,ga]; rfl
    rw [CoreTransfer.cond,condHolds_7,fe,Refine.cmpSpec_CF,cmpSpec_ZF,
      Refine.toNat_lt_or_beq,count,same,limit]; rfl
  rw [test] at pt
  by_cases short : (dword s 0).toNat ≤ 16384
  · rw [decide_eq_true short] at pt
    exact .inr ⟨t,pt,kept,⟨pos,short⟩,by rw [gt,ge,gd,gc,dword,gb,ga]; rfl⟩
  rw [decide_eq_false short] at pt
  exact .inl ⟨t,pt,kept,fun bad => short bad.2⟩

theorem maskCount (p : Point s 0x17ec n vs) :
    ∃ t, AppSend.Path s t 0x1812 ∧
      (∃ h, AppSend.Path s h 0x180f ∧ ServiceStep h t) ∧ Keep s t [1,3,15] ∧
      dword t 3 = if timely s then dword s 15 else 0xffffffff := by
  obtain ⟨a,pa,ga,ea⟩ := (AppSend.Path.start p.here).plain (op := op17ec p.wide) 0x17f3
    (pinned17ec p.wide) ⟨p.rip,p.acc.finishBy⟩ rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.editEffect (op := op17f3 p.wide) 0x17f8 1 0xffffffff
    (pinned17f3 p.wide) pa.ip rfl rfl
  have total : cond b 3 = !decide ((gpr s 0).toNat <
      (memLoad s.external finishByAddr 64).toNat) := by
    have fb : CoreTransfer.status b = CoreTransfer.status a :=
      eb.agrees.agree .flags (by change _ ∉ [Component.reg 1,.rip]; decide) rfl
    have fa : CoreTransfer.status a = cmpSpec (gpr s 0) (memLoad s.external finishByAddr 64) :=
      sameFlags ea.flags
    rw [CoreTransfer.cond,condHolds_3,fb,fa,Refine.cmpSpec_CF]
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op17f8 p.wide) 0x17fc 15
    ((if cond b 3 then dword b 1 else dword b 15).setWidth 64)
    (pinned17f8 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,ed⟩ := pc.plain (op := op17fc p.wide) 0x1803
    (pinned17fc p.wide) ⟨pc.ip,p.acc.deadline.of_external_eq pc.mem⟩ rfl rfl
  have turn : cond d 3 = !decide ((gpr s 0).toNat <
      (memLoad s.external deadlineAddr 64).toNat) := by
    have fd : CoreTransfer.status d = cmpSpec (gpr c 0) (memLoad c.external deadlineAddr 64) :=
      sameFlags ed.flags
    rw [CoreTransfer.cond,condHolds_3,fd,Refine.cmpSpec_CF,pc.mem,gc,gb,ga]; rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op1803 p.wide) 0x1807 15
    ((if cond d 3 then dword d 1 else dword d 15).setWidth 64)
    (pinned1803 p.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op1807 p.wide) 0x1809 3
    ((dword e 3 ^^^ dword e 3).setWidth 64) (pinned1807 p.wide) pe.ip rfl rfl
  obtain ⟨g,pg,gg,eg⟩ := pf.plain (op := op1809 p.wide) 0x180d
    (pinned1809 p.wide) pf.ip rfl rfl
  have zero : (CoreTransfer.status g).CF = (gpr s 0 == 0) := by
    have fg : CoreTransfer.status g = cmpSpec (gpr f 0) 1 := sameFlags eg.flags
    have same : gpr f 0 = gpr s 0 := by rw [gf,ge,gd,gc,gb,ga]; rfl
    rw [fg,Refine.cmpSpec_CF,same,Bool.eq_iff_iff,decide_eq_true_eq,beq_iff_eq,
      ← BitVec.toNat_inj]
    change (gpr s 0).toNat < 1 ↔ (gpr s 0).toNat = 0
    omega
  obtain ⟨h,ph,gh⟩ := pg.edit (op := op180d p.wide) 0x180f 3
    ((dword g 3 - (dword g 3 + BitVec.ofNat 32 (CoreTransfer.status g).CF.toNat)).setWidth 64)
    (pinned180d p.wide) pg.ip rfl rfl
  obtain ⟨t,step,ready,effect,mem⟩ := Ops.advance (i := op180f p.wide)
    (pinned180f p.wide) ph.mapped ph.ready ph.ip
  have ip : t.RIP = pcAt 0x1812 := effect.rip
  have put : ((op180f p.wide).effect h).writes =
      [⟨.reg 3,((dword h 3 ||| dword h 15).setWidth 64)⟩] := rfl
  rw [put] at mem
  have gt : gpr t = setReg (gpr h) 3 ((dword h 3 ||| dword h 15).setWidth 64) := by
    refine written ?_ ?_
    · have w := effect.writes; rw [put] at w; exact w
    · intro k ne
      exact effect.agrees.agree (.reg k) (by
        cases f : ((op180f p.wide).effect h).flags <;>
          simp [Effect.components,put,f] <;> exact ne) rfl
  have edge := ServiceStep.ofStep ph.toAt (op180f p.wide) ph.ip (pinned180f p.wide)
    step (flow := by rw [ip]; decide)
  have pt := ph.next edge ready ip mem
  refine ⟨t,pt,⟨h,ph,edge⟩,?_,?_⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    simp only [gt,gh,gg,gf,ge,gd,gc,gb,ga,setReg,hj.1,hj.2.1,hj.2.2,ite_false]
  have dst : dword t 3 = dword h 3 ||| dword h 15 := by
    rw [dword,gt]; exact lowDword _
  have mask : dword h 3 = 0 - (0 + BitVec.ofNat 32 (gpr s 0 == 0).toNat) := by
    have z : dword g 3 = 0 := by rw [dword,gg,gf,BitVec.xor_self]; rfl
    rw [dword,gh,z,zero]; exact lowDword _
  have keep : dword h 15 = (if cond d 3 then dword d 1 else dword d 15) := by
    rw [dword,gh,gg,gf,ge]; exact lowDword _
  have prev : dword d 15 = (if cond b 3 then dword b 1 else dword b 15) := by
    rw [dword,gd,gc]; exact lowDword _
  have mx : dword d 1 = 0xffffffff := by rw [dword,gd,gc,gb]; rfl
  have nx : dword b 1 = 0xffffffff := by rw [dword,gb]; rfl
  have val : dword b 15 = dword s 15 := by rw [dword,gb,ga]; rfl
  rw [dst,mask,keep,prev,mx,nx,val,turn,total,readMask]
  rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
