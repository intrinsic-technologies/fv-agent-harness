import Harness.Proofs.ServiceSecureSession
import Harness.Proofs.ProcessTransportAppEntryTimes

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

variable {s : Slot.CPU}

theorem session (p : Setup.State s 0x137e)
    (fit : (gpr s 15).toNat + 30000000000 + 999999 < 2^64) :
    Stopped s ∨ ∃ t, Setup.State t 0x13a8 ∧ ProtectedWalk s t ∧ SameTransport s t ∧ stackPtr t = stackPtr s ∧
      StartDelta s t (stackPtr s).toNat ∧ SameFlags s t ∧ gpr t 15 = gpr s 15 ∧
      memLoad t.external finishByAddr 64 = Setup.clockBound s ∧
      (gpr s 15).toNat < (memLoad t.external finishByAddr 64).toNat := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start p.here).edit (op := op137e p.wide) 0x1385 0
    (memLoad s.external finishByAddr 64) (pinned137e p.wide) ⟨p.rip,p.acc.finishBy⟩ rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := op1385 p.wide) 0x1388
    (pinned1385 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op1388 p.wide) 0x1394 0x138a 4
    (pinned1388 p.wide) pb.ip rfl rfl
  have z : cond b 4 = (memLoad s.external finishByAddr 64 == 0) := by
    have flag : (CoreTransfer.status b).ZF = ((gpr a 0 &&& gpr a 0) == 0) := eb.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,flag,BitVec.and_self,ga]; rfl
  rw [z] at pc
  have sc : gpr c 4 = gpr s 4 := by rw [gc,gb,ga]; rfl
  have now : gpr c 15 = gpr s 15 := by rw [gc,gb,ga]; rfl
  have q := p.advance pc.forget sc (by rw [gc,gb,ga]; exact p.bx) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl)
  by_cases zero : memLoad s.external finishByAddr 64 = 0
  · rw [beq_iff_eq.mpr zero] at q
    obtain ⟨t,pt,w,same,sp,d,f,g,y⟩ := writeClockMax q
    have spc : stackPtr c = stackPtr s := sc
    refine .inr ⟨t,pt,pc.safe.join w,(unchanged pc.mem).trans same,sp.trans spc,(Delta.same pc.mem).start.join (spc ▸ d),
      (flags_same pc.mem).then f,g.trans now,by rw [Setup.clockBound,ite_eq_left zero,y],?_⟩
    rw [y]
    change _ < 2^64 - 1 - 999999
    omega
  rw [beq_eq_false_iff_ne.mpr zero] at pc q
  obtain ⟨d,pd,gd,ed⟩ := pc.plain (op := op138a p.wide) 0x138d (pinned138a p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.branch (op := op138d p.wide) 0x13a8 0x138f 2
    (pinned138d p.wide) pd.ip rfl rfl
  have fl : cond d 2 = decide ((gpr s 15).toNat < (memLoad s.external finishByAddr 64).toNat) := by
    have flag : CoreTransfer.status d = cmpSpec (gpr c 15) (gpr c 0) := sameFlags ed.flags
    rw [CoreTransfer.cond,condHolds_2,flag,Refine.cmpSpec_CF,now,gc,gb,ga]; rfl
  rw [fl] at pe
  have se : gpr e 4 = gpr s 4 := by rw [ge,gd,sc]
  have qe := p.advance pe.forget se (by rw [ge,gd]; exact q.bx)
    (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl)
  cases lt : decide ((gpr s 15).toNat < (memLoad s.external finishByAddr 64).toNat) with
  | true =>
    rw [lt] at qe
    exact .inr ⟨e,qe,pe.safe,unchanged pe.mem,se,(Delta.same pe.mem).start,flags_same pe.mem,
      by rw [ge,gd,now],by rw [pe.mem,Setup.clockBound,ite_eq_right zero],
      by rw [pe.mem]; exact of_decide_eq_true lt⟩
  | false =>
    rw [lt] at qe
    obtain ⟨t,pt,gt,_⟩ := (ProtectedPath.start qe.here).plain (op := op138f p.wide) 0x1604
      (pinned138f p.wide) qe.rip rfl rfl
    exact .inl ⟨t,qe.same pt.forget gt,.same (pt.mem.trans pe.mem) ((congrFun gt 4).trans se),
      pt.mem.trans pe.mem,pe.safe.join pt.safe⟩

structure Enabled (s u : Slot.CPU) : Prop where
  point : Setup.State u 0x13c3
  sp : stackPtr u = stackPtr s
  delta : StartDelta s u ((stackPtr s).toNat+24)
  same : SameTransport s u
  verified : memLoad u.external verifiedAddr 8 = memLoad s.external verifiedAddr 8
  connected : memLoad u.external connectedAddr 8 = memLoad s.external connectedAddr 8
  started : memLoad u.external startedAddr 8 = 1

theorem enable (p : Setup.State s 0x137e)
    (fit : (gpr s 15).toNat + 30000000000 + 999999 < 2^64) :
    Stopped s ∨ ∃ t, Enabled s t ∧ ProtectedWalk s t := by
  rcases session p fit with fail | ⟨b,pb,wb,mb,sb,db,fb,_⟩
  · exact .inl fail
  obtain ⟨t,pt,wt,mt,st,dt,v,z,c,_⟩ := markStarted pb
  have both := db.join (sb ▸ dt)
  exact .inr ⟨t,⟨pt,st.trans sb,both.widen (by omega),mb.trans mt,
    v.trans (fb.byte (.inl rfl)),c.trans (fb.byte (.inr (.inl rfl))),z⟩,wb.join wt⟩

theorem afterTime (p : Setup.State s 0x1362) :
    Stopped s ∨ ∃ t, Enabled s t ∧ ProtectedWalk s t := by
  rcases overflow p with fail | ⟨a,q,wa,h,mem,_,fit,now⟩
  · exact .inl fail
  rcases enable q (by rw [now]; exact fit) with ⟨t,pt,d,mt,wt⟩ | ⟨t,g,w⟩
  · exact .inl ⟨t,pt,h.join d,mt.trans mem,wa.join wt⟩
  exact .inr ⟨t,⟨g.point,g.sp.trans h.sp,h.delta.start.join (h.sp ▸ g.delta),
    (unchanged mem).trans g.same,by rw [g.verified,mem],by rw [g.connected,mem],
    g.started⟩,wa.join w⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
