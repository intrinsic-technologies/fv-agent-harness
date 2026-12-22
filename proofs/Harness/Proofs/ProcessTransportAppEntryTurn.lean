import Harness.Proofs.ProcessTransportAppEntryTurnBody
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

theorem ClockRules.forTurn (rules : ClockRules (zone := SiteScope.all) r k t visit halt interval) :
    ClockRules (zone := SiteScope.noFill) r k t visit halt interval := by
  refine ClockRules.mk (zone := SiteScope.noFill) (r := r) (k := k) (t := t)
    (visit := visit) (halt := halt) (interval := interval) ?_ ?_ ?_
  · intro n l m left right
    exact rules.join left right
  · intro n x y link path target
    exact rules.walk link (CleanProtectedWalk.forget path) target
  · intro n i j d x y vs link frame call edge target safe other final ordinary high
    exact rules.sample (d := d) link frame call (CleanProtectedWalk.step edge)
      target safe other final ordinary high

attribute [local instance] SiteScope.noFill

theorem turnClock (rules : ClockRules r k t visit halt interval) (link : visit n s)
    (p : Point s 0x12d6 7 [pcAt 0x1b00]) :
    halt ∨ ∃ m u value, n < m ∧ visit m u ∧
      Clocked (physicalEnv r k t) s u 0x12df (pcAt 0x1b00) value ∧ interval n m := by
  obtain ⟨a,sa⟩ := (p.here.site (pinned12d6 p.wide)).pushReg p.bank.room 0x12d7 5 1
    (op12d6 p.wide).step (op12d6 p.wide).writes rfl rfl rfl
  obtain ⟨pa,_,_,dist⟩ := p.push sa
  obtain ⟨b,hb,gb⟩ := (ProtectedPath.start pa.here).edit (op := op12d7 p.wide) 0x12da 5 (gpr a 4)
    (pinned12d7 p.wide) pa.rip rfl rfl
  have sp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [gb]; rfl
  have pb := pa.after (.same hb.mem) hb.ready hb.ip sp
  obtain ⟨c,call⟩ := pb.here.call pb.bank.room 0x164 0x12df 0xffffee85 (pinned12da p.wide)
    rfl rfl (by decide)
  have push := CertStep.ofStep p.here (op12d6 p.wide) ⟨p.rip,p.bank.room⟩
    (pinned12d6 p.wide) (by decide) (by rw [sa.rip]; decide) sa.step
  have enter := CertStep.ofStep pb.here (op12da p.wide) ⟨pb.rip,pb.bank.room⟩
    (pinned12da p.wide) (by decide) (by rw [call.rip]; decide) call.step
  rcases rules.walk link ((protectedPush p sa push).join hb.safe) (by rw [pb.rip]; decide) with done | ⟨l,le,mid,first⟩
  · exact .inl done
  rcases rules.sample (d := 0) mid pb.toFrame call enter (by decide) (by decide)
      (by decide) (by decide) (by decide) (by have := pb.high; omega)
      with done | ⟨m,x,y,u,value,lt,last,tail,req,resp,back⟩
  · exact .inl done
  have pt : Point u 0x12df 6 [gpr s 5,pcAt 0x1b00] :=
    ⟨back.frame,by rw [back.sp]; exact pb.high,pb.acc.next back.delta⟩
  have mem := Binary.store sa.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  rw [← sa.sp] at mem
  have ch := back.delta
  rw [sp] at ch
  have path := back.path.prepend ((walk_one sa.step).join hb.walk.forget)
  refine .inr ⟨m,u,value,by omega,last,⟨pt,⟨x,y,path⟩,?_,
    by rw [back.sp,sp,sa.sp,pushAddr,BitVec.sub_add_cancel],?_,back.answer,
    ⟨x,y,path,resp,req.request.pos,req.request.syscall,req.request.clockId⟩⟩,rules.join first tail⟩
  · exact ((mem.expand (by omega) (by change (stackPtr a).toNat+8 ≤ _; omega)).then
      (.still hb.mem)).then (ch.expand (by omega) (by omega))
  · intro j hj ne
    rw [back.saved j hj,gb,setReg,ite_eq_right ne,singleKept sa.keep j hj]

theorem turnLeave {a : Slot.CPU} {value : Clock.Reading}
    (p : Point s 0x12d6 7 [pcAt 0x1b00]) (write : DataWritable s deadlineAddr 8)
    (h : Clocked (physicalEnv r k t) s a 0x12df (pcAt 0x1b00) value) :
    ∃ u, ProtectedWalk a u ∧ Turned (physicalEnv r k t) s u value ∧ SameTransport s u := by
  have limit : (pcAt 0x1b00).toNat < memoryLimit Slot.Mem := by decide
  obtain ⟨b,pb,wb,kb,ch,ans,d⟩ := bodyTurn h.atBody (h.change.write write)
  obtain ⟨c,pc,sc⟩ := Launch.Machine.popFrame (c := ⟨0x1323,[0x5d]⟩) pb.toFrame
    (pinned1323 p.wide) 0x1324 5 1 (op1323 p.wide).step (op1323 p.wide).writes rfl rfl rfl
  obtain ⟨u,last⟩ := ret (pc.site (c := ⟨0x1324,[0xc3]⟩) (pinned1324 p.wide)) pc.bank.used.1
    (by rw [pc.bank.top]; exact limit) rfl rfl
  obtain ⟨caller,reply,go,resp,request⟩ := h.sample
  have high : globalEnd ≤ (stackPtr s).toNat - 56 := by have := p.high; omega
  have small : (stackPtr s).toNat - 56 ≤ 2^64 := by have := (stackPtr s).isLt; omega
  have fa := loadBelow (x := finishByAddr) (n := 64) h.change (Nat.le_trans (by decide) high) small
  have da := loadBelow (x := deadlineAddr) (n := 64) h.change (Nat.le_trans (by decide) high) small
  have old : beginOK a (gpr a 0) = beginOK s value.ns := by
    rw [beginOK,fa,h.valueIn,loadBelow (x := verifiedAddr) (n := 8)
      h.change (Nat.le_trans (by decide) high) small]; rfl
  have mem := last.mem.trans sc.mem
  have final := ch.then (Binary.Change.still mem)
  have pop := CertStep.ofStep pb.here (op1323 p.wide) ⟨pb.rip,pb.bank.used.1⟩
    (pinned1323 p.wide) (by decide) (by rw [pc.rip]; decide) sc.step
  have here : At c 0x1324 := ⟨pc.mapped,pc.ready,p.wide,pc.rip⟩
  have leave := CertStep.ofStep here (op1324 p.wide)
    ⟨⟨pc.rip,pc.bank.used.1⟩,by rw [pc.bank.top]; exact limit⟩
    (pinned1324 p.wide) (by decide) (by rw [last.rip,pc.bank.top]; decide) last.step
  have walk := wb.join (.cons pop ⟨fun _ _ => by rw [sc.mem],.still sc.mem⟩ (protectedAt pc.rip)
    (.one leave ⟨fun _ _ => by rw [last.mem],.still last.mem⟩ (protectedAt (last.rip.trans pc.bank.top))))
  have path := go.append walk.walk.forget
  have same := (SameTransport.above h.change (Nat.le_trans (by decide) high)).trans
    (SameTransport.above final (Nat.le_refl _))
  refine ⟨u,walk,⟨⟨_,path⟩,last.ready,
    last.rip.trans (pc.bank.top.trans p.bank.top.symm),?_,?_,⟨a,h.change,final⟩,?_,?_,?_,?_,⟨caller,reply,path,resp,request⟩⟩,same⟩
  · rw [last.rsp,sc.rsp,show stackPtr b = stackPtr a from kb 4 (by decide)]
    exact congrArg (· + 8) h.sp
  · intro j hj
    rw [singleKept last.keep j hj]
    by_cases eq : j = 5
    · subst j; exact sc.set
    have off : ∀ j ∈ preserved, j ≠ 5 → j ∉ ([4,5] : List Reg) ∧ j ∉ ([0,1,2] : List Reg) := by decide
    obtain ⟨x,y⟩ := off j hj eq
    rw [sc.keep j x,kb j y,h.saved j hj eq]
  · apply (flags_stack h.change high).then
    intro x hx
    apply final.other
    rcases hx with rfl|rfl|rfl <;> decide
  · rw [last.keep 0 (by decide),sc.keep 0 (by decide),ans,old]
  · rw [mem,d,old,h.valueIn,da]
  · rw [Secure.loadAbove (x := finishByAddr) (n := 64) final (by decide) (by decide),fa]

theorem turnWith (rules : ClockRules r k t visit halt interval) (link : visit n s)
    (point : Point s 0x12d6 7 [pcAt 0x1b00]) (write : DataWritable s deadlineAddr 8) :
    halt ∨ ∃ m u value, n < m ∧ visit m u ∧
      Turned (physicalEnv r k t) s u value ∧ SameTransport s u ∧ interval n m := by
  rcases turnClock rules link point with done | ⟨l,a,value,lt,mid,h,prior⟩
  · exact .inl done
  obtain ⟨u,path,reply,same⟩ := turnLeave point write h
  have target : WalkTarget u.RIP := by rw [reply.rip,point.bank.top]; decide
  rcases rules.walk mid path target with done | ⟨m,le,last,quiet⟩
  · exact .inl done
  exact .inr ⟨m,u,value,Nat.lt_of_lt_of_le lt le,last,reply,same,rules.join prior quiet⟩

theorem turn : Turn := by
  intro r k n t cfg z s cut view forms dispatch link point write
  rcases turnWith (wireClockRules cfg z cut view forms dispatch).forTurn link point write
    with done | ⟨m,u,value,lt,last,reply,same,quiet⟩
  · exact .inl done
  exact .inr ⟨m,u,value,lt,last,reply,same,.ofNoSend quiet⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
