import Harness.Proofs.ProcessTransportAppEntryStack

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

def Stopped (s : Slot.CPU) : Prop :=
  ∃ t, Setup.State t 0x1604 ∧ Setup.Saved s t ∧ t.external = s.external ∧ ProtectedWalk s t

theorem checkStarted (p : Setup.State s 0x1340) :
    Stopped s ∨ ∃ t, Setup.State t 0x135d ∧ ProtectedWalk s t ∧ Setup.Saved s t ∧ t.external = s.external ∧
      memLoad s.external startedAddr 8 = 0 ∧ gpr s 0 ≠ 0 ∧
      gpr t 7 = 0 ∧ gpr t 15 = gpr s 0 := by
  obtain ⟨a,pa,ga,ea⟩ := (ProtectedPath.start p.here).plain (op := op1340 p.wide) 0x1347
    (pinned1340 p.wide) ⟨p.rip,p.acc.start⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op1347 p.wide) 0x1604 0x134d 5
    (pinned1347 p.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (memLoad s.external startedAddr 8) 0 :=
    sameFlags ea.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF] at pb
  cases started : (memLoad s.external startedAddr 8 == 0) with
  | false =>
    rw [started] at pb
    exact .inl ⟨b,p.same pb.forget (gb.trans ga),.same pb.mem (congrFun (gb.trans ga) 4),pb.mem,pb.safe⟩
  | true =>
    rw [started] at pb
    obtain ⟨c,pc,gc⟩ := pb.edit (op := op134d p.wide) 0x1350 15 (gpr b 0)
      (pinned134d p.wide) pb.ip rfl rfl
    obtain ⟨d,pd,gd,ed⟩ := pc.plain (op := op1350 p.wide) 0x1353
      (pinned1350 p.wide) pc.ip rfl rfl
    obtain ⟨e,pe,ge⟩ := pd.branch (op := op1353 p.wide) 0x1604 0x1359 4
      (pinned1353 p.wide) pd.ip rfl rfl
    have z : cond d 4 = (gpr s 0 == 0) := by
      have flag : (CoreTransfer.status d).ZF = ((gpr c 0 &&& gpr c 0) == 0) := ed.flags.2.2.2.1
      rw [CoreTransfer.cond,condHolds_4,flag,BitVec.and_self,gc,gb,ga]; rfl
    rw [z] at pe
    cases zero : (gpr s 0 == 0) with
    | true =>
      rw [zero] at pe
      have sp : gpr e 4 = gpr s 4 := by rw [ge,gd,gc,gb,ga]; rfl
      exact .inl ⟨e,p.advance pe.forget sp (by rw [ge,gd,gc,gb,ga]; exact p.bx)
        (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl),.same pe.mem sp,pe.mem,pe.safe⟩
    | false =>
      rw [zero] at pe
      obtain ⟨g,pg,gg⟩ := pe.edit (op := op1359 p.wide) 0x135b 3
        ((dword e 3 ^^^ dword e 3).setWidth 64) (pinned1359 p.wide) pe.ip rfl rfl
      obtain ⟨t,pt,gt⟩ := pg.edit (op := op135b p.wide) 0x135d 7
        ((dword g 7 ^^^ dword g 7).setWidth 64) (pinned135b p.wide) pg.ip rfl rfl
      have sp : gpr t 4 = gpr s 4 := by rw [gt,gg,ge,gd,gc,gb,ga]; rfl
      exact .inr ⟨t,p.advance pt.forget sp (by rw [gt,gg,BitVec.xor_self]; rfl)
        (by rw [gt,gg,ge,gd,gc,gb,ga]; rfl) (by rw [gt,gg,ge,gd,gc,gb,ga]; rfl),
        pt.safe,.same pt.mem sp,pt.mem,beq_iff_eq.mp started,beq_eq_false_iff_ne.mp zero,
        by rw [gt,BitVec.xor_self]; rfl,by rw [gt,gg,ge,gd,gc,gb,ga]; rfl⟩

theorem overflow (p : Setup.State s 0x1362) :
    Stopped s ∨ ∃ t, Setup.State t 0x137e ∧ ProtectedWalk s t ∧ Setup.Saved s t ∧ t.external = s.external ∧
      (gpr s 0).msb = false ∧ (gpr s 15).toNat + 30000000000 + 999999 < 2^64 ∧
      gpr t 15 = gpr s 15 := by
  obtain ⟨a,pa,ga,ea⟩ := (ProtectedPath.start p.here).plain (op := op1362 p.wide) 0x1365
    (pinned1362 p.wide) p.rip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op1365 p.wide) 0x1604 0x136b 8
    (pinned1365 p.wide) pa.ip rfl rfl
  have sign : (CoreTransfer.status a).SF = (gpr s 0 &&& gpr s 0).msb := ea.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_8,sign,BitVec.and_self] at pb
  cases neg : (gpr s 0).msb with
  | true =>
    rw [neg] at pb
    exact .inl ⟨b,p.same pb.forget (gb.trans ga),.same pb.mem (congrFun (gb.trans ga) 4),pb.mem,pb.safe⟩
  | false =>
    rw [neg] at pb
    obtain ⟨c,pc,gc⟩ := pb.edit (op := op136b p.wide) 0x1375 0 0xfffffff903cd11c0
      (pinned136b p.wide) pb.ip rfl rfl
    obtain ⟨d,pd,gd,ed⟩ := pc.plain (op := op1375 p.wide) 0x1378
      (pinned1375 p.wide) pc.ip rfl rfl
    obtain ⟨t,pt,gt⟩ := pd.branch (op := op1378 p.wide) 0x1604 0x137e 7
      (pinned1378 p.wide) pd.ip rfl rfl
    have fl : cond d 7 = !decide ((gpr s 15).toNat ≤ 0xfffffff903cd11c0) := by
      have flag : CoreTransfer.status d = cmpSpec (gpr c 15) (gpr c 0) := sameFlags ed.flags
      rw [CoreTransfer.cond,condHolds_7,flag,Refine.cmpSpec_CF,cmpSpec_ZF,
        Refine.toNat_lt_or_beq,gc,gb,ga]; rfl
    have sp : gpr t 4 = gpr s 4 := by rw [gt,gd,gc,gb,ga]; rfl
    have q := p.advance pt.forget sp (by rw [gt,gd,gc,gb,ga]; exact p.bx)
      (by rw [gt,gd,gc,gb,ga]; rfl) (by rw [gt,gd,gc,gb,ga]; rfl)
    rw [fl] at q
    cases safe : decide ((gpr s 15).toNat ≤ 0xfffffff903cd11c0) with
    | false => rw [safe] at q; exact .inl ⟨t,q,.same pt.mem sp,pt.mem,pt.safe⟩
    | true =>
      rw [safe] at q
      exact .inr ⟨t,q,pt.safe,.same pt.mem sp,pt.mem,rfl,by have := of_decide_eq_true safe; omega,
        by rw [gt,gd,gc,gb,ga]; rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
