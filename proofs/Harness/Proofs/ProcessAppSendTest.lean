import Harness.Proofs.ProcessAppSendPath
import Harness.Proofs.ServiceSecureSend

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Secure
open Http.Cpu (At)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s t u root : Slot.CPU} {n : Nat} {vs : List Word} {xs : Bytes}

theorem sendTime (p : Secure.Point s 0x172d n vs) :
    ∃ t, Path s t (if timely s then 0x1744 else 0x177c) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (Path.start p.here).plain (op := op172d p.wide) 0x1730
    (pinned172d p.wide) p.rip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op1730 p.wide) 0x177c 0x1732 4
    (pinned1730 p.wide) pa.ip rfl rfl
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
    obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := op1732 p.wide) 0x1739
      (pinned1732 p.wide) ⟨pb.ip,p.acc.deadline.of_external_eq pb.mem⟩ rfl rfl
    obtain ⟨d,pd,gd⟩ := pc.branch (op := op1739 p.wide) 0x177c 0x173b 3
      (pinned1739 p.wide) pc.ip rfl rfl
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
      obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := op173b p.wide) 0x1742
        (pinned173b p.wide) ⟨pd.ip,p.acc.finishBy.of_external_eq pd.mem⟩ rfl rfl
      obtain ⟨t,pt,gt⟩ := pe.branch (op := op1742 p.wide) 0x177c 0x1744 3
        (pinned1742 p.wide) pe.ip rfl rfl
      have fe : cond e 3 = !decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat) := by
        have f : CoreTransfer.status e = cmpSpec (gpr d 0) (memLoad d.external finishByAddr 64) :=
          sameFlags ee.flags
        rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF,pd.mem,same]
      rw [fe] at pt
      cases second : decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat) <;>
        rw [second] at pt <;> exact ⟨t,pt,gt.trans (ge.trans same)⟩

theorem writeArgs (p : At s 0x1744) :
    ∃ t, Path s t 0x175f ∧ Keep s t [0,2,6,7,13] ∧
      gpr t 7 = gpr s 12 ∧ gpr t 6 = gpr s 15 ∧ gpr t 2 = gpr t 13 ∧
      (gpr t 13).toNat = min (gpr s 14).toNat 16384 := by
  obtain ⟨a,pa,ga⟩ := (Path.start p).edit (op := op1744 p.wide) 0x1749 0 16384
    (pinned1744 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := op1749 p.wide) 0x174c
    (pinned1749 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := pb.editEffect (op := op174c p.wide) 0x1752 13 16384
    (pinned174c p.wide) pb.ip rfl rfl
  have f : cond c 2 = decide ((gpr s 14).toNat < 16384) := by
    have fc : CoreTransfer.status c = CoreTransfer.status b :=
      ec.agrees.agree .flags (by change _ ∉ [Component.reg 13,.rip]; decide) rfl
    have fb : CoreTransfer.status b = cmpSpec (gpr a 14) (gpr a 0) := sameFlags eb.flags
    rw [CoreTransfer.cond,condHolds_2,fc,fb,Refine.cmpSpec_CF,ga]; rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op1752 p.wide) 0x1756 13
    (if cond c 2 then gpr c 14 else gpr c 13) (pinned1752 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op1756 p.wide) 0x1759 7 (gpr d 12)
    (pinned1756 p.wide) pd.ip rfl rfl
  obtain ⟨l,pl,gl⟩ := pe.edit (op := op1759 p.wide) 0x175c 6 (gpr e 15)
    (pinned1759 p.wide) pe.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pl.edit (op := op175c p.wide) 0x175f 2 (gpr l 13)
    (pinned175c p.wide) pl.ip rfl rfl
  refine ⟨t,pt,?_,by rw [gt,gl,ge,gd,gc,gb,ga]; rfl,by rw [gt,gl,ge,gd,gc,gb,ga]; rfl,
    by rw [gt]; rfl,?_⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    simp only [gt,gl,ge,gd,gc,gb,ga,setReg,hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.1,hj.2.2.2.2,ite_false]
  · rw [gt,gl,ge,gd,gc,gb,ga,f]
    change (if decide ((gpr s 14).toNat < 16384) then gpr s 14 else (16384 : Word)).toNat = _
    split
    · rename_i h; rw [decide_eq_true_eq] at h; omega
    · rename_i h; rw [decide_eq_true_eq] at h
      change 16384 = _; omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
