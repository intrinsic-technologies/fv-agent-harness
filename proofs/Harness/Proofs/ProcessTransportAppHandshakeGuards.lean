import Harness.Proofs.ProcessTransportAppHandshakeRoute
import Harness.Proofs.ProcessAppSendPath

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s v : Slot.CPU} {i j : Nat}

def Test (s : Slot.CPU) (i : Nat) (accept : Bool) : Prop :=
  ∃ t, AppSend.Path s t (if accept then i else 0x1604) ∧ gpr t = gpr s

theorem asCpu (h : AppSend.Path s v i) : Http.Cpu.Path s v i :=
  ⟨h.toAt,AppSend.forget h.walk,h.mem⟩

theorem connectTest (p : Setup.State s 0x1568) : Test s 0x1570 (dword s 0 == 0) := by
  obtain ⟨x,px,gx,ex⟩ := (AppSend.Path.start p.here).plain (op := op1568 p.wide) 0x156a
    (pinned1568 p.wide) p.rip rfl rfl
  obtain ⟨y,py,gy⟩ := px.branch (op := op156a p.wide) 0x1604 0x1570 5
    (pinned156a p.wide) px.ip rfl rfl
  have flag : cond x 5 = !(dword s 0 == 0) := by
    have z : (CoreTransfer.status x).ZF = ((dword s 0 &&& dword s 0) == 0) := ex.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]
  rw [flag] at py
  refine ⟨y,?_,gy.trans gx⟩
  cases e : (dword s 0 == 0) <;> rw [e] at py <;> exact py

theorem handshakeTest (p : Setup.State s 0x1583) : Test s 0x1587 (dword s 0 == 0) := by
  obtain ⟨x,px,gx,ex⟩ := (AppSend.Path.start p.here).plain (op := op1583 p.wide) 0x1585
    (pinned1583 p.wide) p.rip rfl rfl
  obtain ⟨y,py,gy⟩ := px.branch (op := op1585 p.wide) 0x1604 0x1587 5
    (pinned1585 p.wide) px.ip rfl rfl
  have flag : cond x 5 = !(dword s 0 == 0) := by
    have z : (CoreTransfer.status x).ZF = ((dword s 0 &&& dword s 0) == 0) := ex.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]
  rw [flag] at py
  refine ⟨y,?_,gy.trans gx⟩
  cases e : (dword s 0 == 0) <;> rw [e] at py <;> exact py

theorem verifyTest (p : Setup.State s 0x15bb) : Test s 0x15bf (dword s 0 == 0) := by
  obtain ⟨x,px,gx,ex⟩ := (AppSend.Path.start p.here).plain (op := op15bb p.wide) 0x15bd
    (pinned15bb p.wide) p.rip rfl rfl
  obtain ⟨y,py,gy⟩ := px.branch (op := op15bd p.wide) 0x1604 0x15bf 5
    (pinned15bd p.wide) px.ip rfl rfl
  have flag : cond x 5 = !(dword s 0 == 0) := by
    have z : (CoreTransfer.status x).ZF = ((dword s 0 &&& dword s 0) == 0) := ex.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]
  rw [flag] at py
  refine ⟨y,?_,gy.trans gx⟩
  cases e : (dword s 0 == 0) <;> rw [e] at py <;> exact py

theorem peerTest (p : Setup.State s 0x15cb) : Test s 0x15d0 (!(gpr s 0 == 0)) := by
  obtain ⟨x,px,gx,ex⟩ := (AppSend.Path.start p.here).plain (op := op15cb p.wide) 0x15ce
    (pinned15cb p.wide) p.rip rfl rfl
  obtain ⟨y,py,gy⟩ := px.branch (op := op15ce p.wide) 0x1604 0x15d0 4
    (pinned15ce p.wide) px.ip rfl rfl
  have flag : cond x 4 = (gpr s 0 == 0) := by
    have z : (CoreTransfer.status x).ZF = ((gpr s 0 &&& gpr s 0) == 0) := ex.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]
  rw [flag] at py
  refine ⟨y,?_,gy.trans gx⟩
  cases e : (gpr s 0 == 0) <;> rw [e] at py <;> exact py

theorem negotiatedTest (p : Setup.State s 0x15dc) : Test s 0x15e1 (!(gpr s 0 == 0)) := by
  obtain ⟨x,px,gx,ex⟩ := (AppSend.Path.start p.here).plain (op := op15dc p.wide) 0x15df
    (pinned15dc p.wide) p.rip rfl rfl
  obtain ⟨y,py,gy⟩ := px.branch (op := op15df p.wide) 0x1604 0x15e1 4
    (pinned15df p.wide) px.ip rfl rfl
  have flag : cond x 4 = (gpr s 0 == 0) := by
    have z : (CoreTransfer.status x).ZF = ((gpr s 0 &&& gpr s 0) == 0) := ex.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]
  rw [flag] at py
  refine ⟨y,?_,gy.trans gx⟩
  cases e : (gpr s 0 == 0) <;> rw [e] at py <;> exact py

theorem compareTest (p : Setup.State s 0x15f0) : Test s 0x15f4 (dword s 0 == 0) := by
  obtain ⟨x,px,gx,ex⟩ := (AppSend.Path.start p.here).plain (op := op15f0 p.wide) 0x15f2
    (pinned15f0 p.wide) p.rip rfl rfl
  obtain ⟨y,py,gy⟩ := px.branch (op := op15f2 p.wide) 0x1604 0x15f4 5
    (pinned15f2 p.wide) px.ip rfl rfl
  have flag : cond x 5 = !(dword s 0 == 0) := by
    have z : (CoreTransfer.status x).ZF = ((dword s 0 &&& dword s 0) == 0) := ex.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]
  rw [flag] at py
  refine ⟨y,?_,gy.trans gx⟩
  cases e : (dword s 0 == 0) <;> rw [e] at py <;> exact py

theorem versionTest (p : Setup.State s 0x15a3) :
    Test s 0x15af (memLoad s.external versionAddr 32 == 0x304) := by
  obtain ⟨a,pa,ga,ea⟩ := (AppSend.Path.start p.here).plain (op := op15a3 p.wide) 0x15ad
    (pinned15a3 p.wide) ⟨p.rip,p.access.version⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op15ad p.wide) 0x1604 0x15af 5
    (pinned15ad p.wide) pa.ip rfl rfl
  have f : cond a 5 = !(memLoad s.external versionAddr 32 == 0x304) := by
    have z : CoreTransfer.status a = cmpSpec (memLoad s.external versionAddr 32) 0x304 :=
      sameFlags ea.flags
    rw [CoreTransfer.cond,condHolds_5,z,cmpSpec_ZF]
  rw [f] at pb
  refine ⟨b,?_,gb.trans ga⟩
  cases e : (memLoad s.external versionAddr 32 == 0x304) <;> rw [e] at pb <;> exact pb

theorem timeTest (p : Setup.State s 0x158c) : Test s 0x15a3 (timely s) := by
  unfold Test
  obtain ⟨a,pa,ga,ea⟩ := (AppSend.Path.start p.here).plain (op := op158c p.wide) 0x158f
    (pinned158c p.wide) p.rip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op158f p.wide) 0x1604 0x1591 4
    (pinned158f p.wide) pa.ip rfl rfl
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
    obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := op1591 p.wide) 0x1598
      (pinned1591 p.wide) ⟨pb.ip,p.acc.deadline.of_external_eq pb.mem⟩ rfl rfl
    obtain ⟨d,pd,gd⟩ := pc.branch (op := op1598 p.wide) 0x1604 0x159a 3
      (pinned1598 p.wide) pc.ip rfl rfl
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
      obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := op159a p.wide) 0x15a1
        (pinned159a p.wide) ⟨pd.ip,p.acc.finishBy.of_external_eq pd.mem⟩ rfl rfl
      obtain ⟨t,pt,gt⟩ := pe.branch (op := op15a1 p.wide) 0x1604 0x15a3 3
        (pinned15a1 p.wide) pe.ip rfl rfl
      have fe : cond e 3 = !decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat) := by
        have f : CoreTransfer.status e = cmpSpec (gpr d 0) (memLoad d.external finishByAddr 64) :=
          sameFlags ee.flags
        rw [CoreTransfer.cond,condHolds_3,f,Refine.cmpSpec_CF,pd.mem,same]
      rw [fe] at pt
      cases second : decide ((gpr s 0).toNat < (memLoad s.external finishByAddr 64).toNat) <;>
        rw [second] at pt <;> exact ⟨t,pt,gt.trans (ge.trans same)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
