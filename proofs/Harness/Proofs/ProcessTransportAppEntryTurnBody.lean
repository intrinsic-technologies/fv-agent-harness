import Harness.Proofs.ProcessTransportAppEntryStack
import Harness.Proofs.ProcessScrubCleanWalk

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open _root_.Harness.Spec.Headline (WireFromTls)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local instance] SiteScope.noFill

variable {s : Slot.CPU} {n : Nat} {vs : List Word}

theorem guardTurn (p : Point s 0x12df n vs) :
    ∃ t, ProtectedPath s t (if beginOK s (gpr s 0) then 0x130a else 0x1323) ∧
      Keep s t [0,1,2] ∧ gpr t 1 = gpr s 0 ∧ gpr t 0 = 0 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p.here).edit (op := op12df p.wide) 0x12e2 1 (gpr s 0)
    (pinned12df p.wide) p.rip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op12e2 p.wide) 0x12e4 0
    ((dword a 0 ^^^ dword a 0).setWidth 64) (pinned12e2 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := op12e4 p.wide) 0x12eb
    (pinned12e4 p.wide) ⟨pb.ip,p.acc.verified.of_external_eq pb.mem⟩ rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.branch (op := op12eb p.wide) 0x1323 0x12ed 5
    (pinned12eb p.wide) pc.ip rfl rfl
  have vf : cond c 5 = !(memLoad s.external verifiedAddr 8 == 1) := by
    have f : CoreTransfer.status c = cmpSpec (memLoad b.external verifiedAddr 8) 1 :=
      sameFlags ec.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF,pb.mem]
  have kd : Keep s d [0,1,2] := by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    simp only [gd,gc,gb,ga,setReg,hj.1,hj.2.1,ite_false]
  have xd : gpr d 1 = gpr s 0 := by rw [gd,gc,gb,ga]; rfl
  have zd : gpr d 0 = 0 := by rw [gd,gc,gb,BitVec.xor_self]; rfl
  rw [vf] at pd
  unfold beginOK canBegin
  cases verified : (memLoad s.external verifiedAddr 8 == 1) with
  | false => rw [verified] at pd; exact ⟨d,pd,kd,xd,zd⟩
  | true =>
    rw [verified] at pd
    obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := op12ed p.wide) 0x12f0
      (pinned12ed p.wide) pd.ip rfl rfl
    obtain ⟨f,pf,gf⟩ := pe.branch (op := op12f0 p.wide) 0x1323 0x12f2 4
      (pinned12f0 p.wide) pe.ip rfl rfl
    have z : cond e 4 = (gpr s 0 == 0) := by
      have flag : (CoreTransfer.status e).ZF = ((gpr d 1 &&& gpr d 1) == 0) := ee.flags.2.2.2.1
      rw [CoreTransfer.cond,condHolds_4,flag,BitVec.and_self,xd]
    rw [z] at pf
    cases zero : (gpr s 0 == 0) with
    | true =>
      rw [zero] at pf
      exact ⟨f,pf,fun j hj => by rw [gf,ge,kd _ hj],by rw [gf,ge,xd],by rw [gf,ge,zd]⟩
    | false =>
      rw [zero] at pf
      obtain ⟨g,pg,gg⟩ := pf.edit (op := op12f2 p.wide) 0x12fc 2 0xffffffe40f714fff
        (pinned12f2 p.wide) pf.ip rfl rfl
      obtain ⟨l,pl,gl,el⟩ := pg.plain (op := op12fc p.wide) 0x12ff
        (pinned12fc p.wide) pg.ip rfl rfl
      obtain ⟨m,pm,gm⟩ := pl.branch (op := op12ff p.wide) 0x1323 0x1301 7
        (pinned12ff p.wide) pl.ip rfl rfl
      have xg : gpr g 1 = gpr s 0 := by rw [gg,gf,ge]; exact xd
      have fl : cond l 7 = !decide ((gpr s 0).toNat ≤ 0xffffffe40f714fff) := by
        have flag : CoreTransfer.status l = cmpSpec (gpr g 1) (gpr g 2) := sameFlags el.flags
        rw [CoreTransfer.cond,condHolds_7,flag,Refine.cmpSpec_CF,cmpSpec_ZF,
          Refine.toNat_lt_or_beq,xg,gg]; rfl
      rw [fl] at pm
      have km : Keep s m [0,1,2] := by
        intro j hj
        rw [gm,gl,gg,gf,ge,setReg,ite_eq_right (by simp at hj ⊢; exact hj.2.2),kd _ hj]
      have xm : gpr m 1 = gpr s 0 := by rw [gm,gl,xg]
      have zm : gpr m 0 = 0 := by rw [gm,gl,gg,gf,ge]; exact zd
      cases safe : decide ((gpr s 0).toNat ≤ 0xffffffe40f714fff) with
      | false => rw [safe] at pm; exact ⟨m,pm,km,xm,zm⟩
      | true =>
        rw [safe] at pm
        obtain ⟨q,pq,gq,eq⟩ := pm.plain (op := op1301 p.wide) 0x1308
          (pinned1301 p.wide) ⟨pm.ip,p.acc.finishBy.of_external_eq pm.mem⟩ rfl rfl
        obtain ⟨t,pt,gt⟩ := pq.branch (op := op1308 p.wide) 0x1323 0x130a 3
          (pinned1308 p.wide) pq.ip rfl rfl
        have fq : cond q 3 = !decide ((gpr s 0).toNat <
            (memLoad s.external finishByAddr 64).toNat) := by
          have flag : CoreTransfer.status q = cmpSpec (gpr m 1) (memLoad m.external finishByAddr 64) :=
            sameFlags eq.flags
          rw [CoreTransfer.cond,condHolds_3,flag,Refine.cmpSpec_CF,xm,pm.mem]
        rw [fq] at pt
        cases last : decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat) <;>
          rw [last] at pt <;> exact ⟨t,pt,fun j hj => by rw [gt,gq,km _ hj],
            by rw [gt,gq,xm],by rw [gt,gq,zm]⟩

theorem writeDeadline (p : Point s 0x130a n vs) (write : DataWritable s deadlineAddr 8) :
    ∃ t, Point t 0x1323 n vs ∧ ProtectedWalk s t ∧ Keep s t [0,1] ∧ gpr t 0 = 1 ∧
      Binary.Change s t deadlineAddr.toNat (deadlineAddr.toNat+8) ∧
      memLoad t.external deadlineAddr 64 = gpr s 1 + 120000000000 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p.here).edit (op := op130a p.wide) 0x1314 0 120000000000
    (pinned130a p.wide) p.rip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1314 p.wide) 0x1317 1
    (gpr a 1 + gpr a 0) (pinned1314 p.wide) pa.ip rfl rfl
  have q := p.after (.same pb.mem) pb.ready pb.ip (by change gpr b 4 = _; rw [gb,ga]; rfl)
  have w := (Binary.Change.still (lo := 0) (hi := 0) pb.mem).write write
  obtain ⟨c,pc,sc,gc,ch,val⟩ := storeWord (op := op1317 p.wide) q 0x131e deadlineAddr
    (gpr b 1) (pinned1317 p.wide) ⟨q.rip,w⟩ rfl rfl w (by decide) (Nat.le_trans (by decide) q.top)
  obtain ⟨t,pt,gt⟩ := (ProtectedPath.start pc.here).edit (op := op131e p.wide) 0x1323 0 1
    (pinned131e p.wide) pc.rip rfl rfl
  have sp : stackPtr t = stackPtr c := by change gpr t 4 = _; rw [gt]; rfl
  have edge := CertStep.ofStep q.here (op1317 p.wide) ⟨q.rip,w⟩ (pinned1317 p.wide)
    (by decide) (by rw [pc.rip]; decide) sc
  refine ⟨t,pc.after (.same pt.mem) pt.ready pt.ip sp,pb.safe.join (.cons edge
    ⟨Code.preserve ch (by decide) (by decide),.outside ch (by decide)⟩ (protectedAt pc.rip) pt.safe),
    ?_,by rw [gt]; rfl,((Binary.Change.still pb.mem).then ch).then (.still pt.mem),?_⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    simp only [gt,gc,gb,ga,setReg,hj.1,hj.2,ite_false]
  · rw [pt.mem,val,gb,ga]; rfl

theorem bodyTurn (p : Point s 0x12df n vs) (write : DataWritable s deadlineAddr 8) :
    ∃ t, Point t 0x1323 n vs ∧ ProtectedWalk s t ∧ Keep s t [0,1,2] ∧
      Binary.Change s t deadlineAddr.toNat (deadlineAddr.toNat+8) ∧
      gpr t 0 = (if beginOK s (gpr s 0) then 1 else 0) ∧
      memLoad t.external deadlineAddr 64 =
        if beginOK s (gpr s 0) then gpr s 0 + 120000000000 else memLoad s.external deadlineAddr 64 := by
  obtain ⟨a,ha,ka,x,z⟩ := guardTurn p
  have qa := p.after (.same ha.mem) ha.ready ha.ip (ka 4 (by decide))
  cases h : beginOK s (gpr s 0) with
  | false =>
    rw [h] at qa
    exact ⟨a,qa,ha.safe,ka,.still ha.mem,z,by rw [ha.mem]; rfl⟩
  | true =>
    rw [h] at qa
    obtain ⟨t,pt,wt,kt,v,ch,deadline⟩ := writeDeadline qa
      ((Binary.Change.still (lo := 0) (hi := 0) ha.mem).write write)
    refine ⟨t,pt,ha.safe.join wt,?_,(Binary.Change.still ha.mem).then ch,v,by rw [deadline,x]; rfl⟩
    intro j hj
    rw [kt j (by simp at hj ⊢; exact ⟨hj.1,hj.2.1⟩),ka j hj]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
