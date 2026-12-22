import Harness.Proofs.ProcessTransportAppEntryStack
import Harness.Proofs.ProcessTransportAppEntryClock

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

variable {r : KernelRun} {k n t : Nat} {s : Slot.CPU}
    {visit : Nat → Slot.CPU → Prop} {halt : Prop} {interval : Nat → Nat → Prop}

theorem opening (rules : ClockRules r k t visit halt interval) (link : visit n s)
    (p : Point s 0x1325 17 [pcAt 0x1af5]) (mac : gpr s 7 = accessAddr)
    (access : StartAccess s) (room : WritableRange s (stackPtr s - 72) 6) :
    halt ∨ ∃ m v first, n < m ∧ visit m v ∧ SameTransport s v ∧
      Setup.Opening (physicalEnv r k t) s v (pcAt 0x1af5) first := by
  obtain ⟨a,pa,wa,saved,da,fa,sa,dist,bp,ka,za⟩ := enterStack p
  obtain ⟨u,pu,gu⟩ := (ProtectedPath.start pa.here).edit (op := op1332 p.wide) 0x1336 4 (gpr a 4 - 24)
    (pinned1332 p.wide) pa.rip rfl rfl
  obtain ⟨b,hb,gb⟩ := pu.edit (op := op1336 p.wide) 0x1339 14 (gpr u 7)
    (pinned1336 p.wide) pu.ip rfl rfl
  have sp : stackPtr b = stackPtr a - 24 := by change gpr b 4 = _; rw [gb,gu]; rfl
  have z : stackPtr b = stackPtr a - 8 - 8 - 8 := by
    rw [sp,BitVec.sub_sub,BitVec.sub_sub]; rfl
  have high := pa.high
  have dist' : (stackPtr b).toNat + 24 = (stackPtr a).toNat := by
    rw [sp,BitVec.toNat_sub_of_le (by change 24 ≤ (stackPtr a).toNat; omega)]
    change (stackPtr a).toNat-24+24 = _; omega
  have mem : Binary.Change a b 0 0 := .still hb.mem
  have pb : Point b 0x1339 8 [] := by
    refine ⟨⟨hb.mapped,p.wide,hb.ready,hb.ip,?_,trivial⟩,by omega,pa.acc.next mem⟩
    rw [z]; exact pa.bank.free.2.2.2.2.2.2.2.2.2.move mem
  obtain ⟨x0,call⟩ := pb.here.call pb.bank.room 0x164 0x133e 0xffffee26
    (pinned1339 p.wide) rfl rfl (by decide)
  have enter := CertStep.ofStep pb.here (op1339 p.wide) ⟨pb.rip,pb.bank.room⟩
    (pinned1339 p.wide) (by decide) (by rw [call.rip]; decide) call.step
  have pre := wa.join hb.safe
  rcases rules.walk link pre (by rw [pb.rip]; decide) with done | ⟨l,le,mid,_⟩
  · exact .inl done
  rcases rules.sample (d := 2) mid pb.toFrame call enter (by decide) (by decide)
      (by decide) (by decide) (by decide) (by change globalEnd + 48 ≤ (stackPtr b).toNat; have := pb.high; omega)
      with done | ⟨j,x,y,c,first,lt,after,_,_,resp,backClock⟩
  · exact .inl done
  have clockMem := backClock.delta
  have hi : globalEnd ≤ (stackPtr b).toNat - 48 := by have := pb.high; omega
  have pc : Point c 0x133e 8 [] :=
    ⟨backClock.frame,by rw [backClock.sp]; exact pb.high,pb.acc.next clockMem⟩
  have hc : Stable (physicalEnv r k t) b c :=
    ⟨⟨⟨_,backClock.path⟩,backClock.sp,.stack clockMem hi (Nat.le_refl _)⟩,
      backClock.saved,flags_stack clockMem hi⟩
  obtain ⟨v,ht,gt⟩ := (ProtectedPath.start pc.here).edit (op := op133e p.wide) 0x1340 3
    ((dword c 3 ^^^ dword c 3).setWidth 64) (pinned133e p.wide) pc.rip rfl rfl
  have d := hc.delta.join (.same ht.mem)
  have total := (da.join (.same hb.mem)).join (d.widen (by omega))
  have ch := (Binary.Change.still hb.mem).then d.change
  have st : stackPtr v = stackPtr b := by change gpr v 4 = _; rw [gt]; exact hc.sp
  have back : stackPtr v + 24 = stackPtr a := by rw [st,sp,BitVec.sub_add_cancel]
  have eq : stackPtr s = stackPtr v + 72 := by
    rw [← sa,← back]; simp only [BitVec.add_assoc]; rfl
  have atT : Setup.State v 0x1340 := by
    refine ⟨pb.after d ht.ready ht.ip st,access.next total.start,
      by rw [gt,BitVec.xor_self]; rfl,?_,?_,?_,?_,?_,?_,by rw [st]; omega⟩
    · rw [gt]; change gpr c 14 = _
      rw [hc.kept 14 (by decide),gb]; change gpr u 7 = _
      rw [gu]; exact (ka 7 (by decide)).trans mac
    · rw [gt]; change gpr c 5 = _
      rw [hc.kept 5 (by decide),gb,gu]; change gpr a 5 = _
      rw [bp,eq,BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
    · rw [eq,BitVec.add_sub_cancel] at room; exact room.move total.change
    · rw [st,z]; exact ch.write pa.bank.free.2.2.2.2.2.2.2.1
    · rw [st,z,BitVec.sub_add_cancel]; exact ch.write pa.bank.free.2.2.2.2.1
    · rw [st,z,show (16 : Word) = 8 + 8 by rfl,← BitVec.add_assoc,BitVec.sub_add_cancel,
        BitVec.sub_add_cancel]; exact ch.write pa.bank.free.2.1
  rcases rules.walk after ht.safe (by rw [ht.ip]; decide) with done | ⟨m,later,last,_⟩
  · exact .inl done
  have same := (saved.trans (unchanged hb.mem)).trans
    ((SameTransport.above clockMem (Nat.le_trans (by decide) hi)).trans (unchanged ht.mem))
  refine .inr ⟨m,v,first,by omega,last,same,atT,
    ⟨x,y,(backClock.path.prepend pre.walk.forget).append ht.walk.forget,resp⟩,
    by rw [gt]; exact backClock.answer,total,((fa.then (flags_same hb.mem)).then hc.flags).then
      (flags_same ht.mem),?_,by rw [st]; omega,?_,?_,by rw [back,sa]⟩
  · intro zero
    rw [ht.mem]
    exact arenaStack clockMem (by have := pb.high; omega) (by rw [hb.mem]; exact za zero)
  · rw [back]; exact pa.bank.used.move ch (by omega)
  · rw [back]; exact pa.bank.free.low

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
