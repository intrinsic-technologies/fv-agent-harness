import Harness.Proofs.ProcessTransportAppFinishGuards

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

variable {ra bx bp w : Word}

theorem savedPush {i j n : Nat} (p : Point s i (n+1) vs)
    (push : Pushed s u j w) : SameTransport s u := by
  obtain ⟨q,_,_,_⟩ := p.push push
  have change := Binary.store push.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  rw [← push.sp] at change
  exact SameTransport.above change (Nat.le_trans (by decide) q.top)

theorem enterStack (p : Point s 0x182c 9 [ra]) :
    ∃ t w, Point t 0x1832 6 [w,gpr s 3,gpr s 5,ra] ∧ AppSend.CleanWalk s t ∧ Segment s t ∧
      Delta s t (stackPtr s).toNat ∧ stackPtr t + 8 + 8 + 8 = stackPtr s ∧
      (stackPtr t).toNat + 24 = (stackPtr s).toNat ∧
      SameFlags s t ∧ SameTransport s t ∧
      ∀ j ∈ preserved, j ≠ 5 → gpr t j = gpr s j := by
  obtain ⟨a,sa⟩ := (p.here.site (pinned182c p.wide)).pushReg p.bank.room
    0x182d 5 1 (op182c p.wide).step (op182c p.wide).writes rfl rfl rfl
  obtain ⟨pa,da,fa,la⟩ := p.push sa
  obtain ⟨b,h,gb⟩ := (Route.start pa.here).edit (op := op182d p.wide) 0x1830 5
    (gpr a 4) (pinned182d p.wide) pa.rip rfl rfl
  have sp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [gb]; rfl
  have pb := pa.after (.same h.mem) h.ready h.ip sp
  obtain ⟨c,sc⟩ := (pb.here.site (pinned1830 p.wide)).pushReg pb.bank.room
    0x1831 3 1 (op1830 p.wide).step (op1830 p.wide).writes rfl rfl rfl
  obtain ⟨pc,dc,fc,lc⟩ := pb.push sc
  obtain ⟨t,st⟩ := (pc.here.site (pinned1831 p.wide)).pushReg pc.bank.room
    0x1832 0 1 (op1831 p.wide).step (op1831 p.wide).writes rfl rfl rfl
  obtain ⟨pt,dt,ft,lt⟩ := pc.push st
  have wa := AppSend.cleanSingle p.here (op182c p.wide) ⟨p.rip,p.bank.room⟩ (pinned182c p.wide)
    sa.step sa.rip
  have wc := AppSend.cleanSingle pb.here (op1830 p.wide) ⟨pb.rip,pb.bank.room⟩ (pinned1830 p.wide)
    sc.step sc.rip
  have wt := AppSend.cleanSingle pc.here (op1831 p.wide) ⟨pc.rip,pc.bank.room⟩ (pinned1831 p.wide)
    st.step st.rip
  have ea := AppFinish.single p.here (op182c p.wide) ⟨p.rip,p.bank.room⟩ (pinned182c p.wide)
    sa.step sa.rip (.push p sa)
  have ec := AppFinish.single pb.here (op1830 p.wide) ⟨pb.rip,pb.bank.room⟩ (pinned1830 p.wide)
    sc.step sc.rip (.push pb sc)
  have et := AppFinish.single pc.here (op1831 p.wide) ⟨pc.rip,pc.bank.room⟩ (pinned1831 p.wide)
    st.step st.rip (.push pc st)
  have bx' : gpr b 3 = gpr s 3 := by rw [gb]; exact sa.keep 3 (by decide)
  rw [bx'] at pt
  rw [sp] at lc
  refine ⟨t,_,pt,wa.join (h.clean.join (wc.join wt)),
    ea.join (h.steps.join (ec.join et)),
    (da.join (.same h.mem)).join ((dc.join (dt.widen (by rw [sp]; omega))).widen
      (by rw [sp]; omega)),?_,by omega,
    (fa.then (flags_same h.mem)).then (fc.then ft),
    ((savedPush p sa).trans (u := b) (fun _ _ => by rw [h.mem])).trans
      ((savedPush pb sc).trans (savedPush pc st)),?_⟩
  · rw [st.sp,pushAddr,BitVec.sub_add_cancel,sc.sp,pushAddr,BitVec.sub_add_cancel,
      sp,sa.sp,pushAddr,BitVec.sub_add_cancel]
  · intro j hj ne
    rw [singleKept st.keep j hj,singleKept sc.keep j hj,gb,setReg,ite_eq_right ne,
      singleKept sa.keep j hj]

theorem quickReturn (p : Launch.Machine.Frame s 0x18cb n [pcAt 0x1b97]) :
    ∃ u, Segment s u ∧ At u 0x1b97 ∧ stackPtr u = stackPtr s + 8 ∧ Kept s u ∧
      u.external = s.external := by
  have h : At s 0x18cb := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  have limit : (stackTop s).toNat < memoryLimit Slot.Mem := by
    rw [p.bank.top]
    exact Nat.lt_of_lt_of_le (by decide) p.wide
  obtain ⟨u,last⟩ := ret (h.site (pinned18cb p.wide)) p.bank.used.1 limit rfl rfl
  have ip := last.rip.trans p.bank.top
  have walk := AppFinish.single h (op18cb p.wide) ⟨⟨h.ip,p.bank.used.1⟩,limit⟩
    (pinned18cb p.wide) last.step ip (.same last.mem)
  refine ⟨u,walk,⟨?_,last.ready,p.wide,ip⟩,last.rsp,singleKept last.keep,last.mem⟩
  intro i hi
  rw [last.mem]
  exact p.mapped i hi

theorem leaveStack (p : Point s 0x18c5 6 [w,bx,bp,pcAt 0x1b97])
    :
    ∃ t, Segment s t ∧ At t 0x1b97 ∧
      stackPtr t = stackPtr s + 8 + 8 + 8 + 8 ∧ t.external = s.external ∧
      gpr t 3 = bx ∧ gpr t 5 = bp ∧ Keep s t [3,4,5] := by
  obtain ⟨a,pa,ga⟩ := (Route.start p.here).edit (op := op18c5 p.wide) 0x18c9 4
    (gpr s 4 + 8) (pinned18c5 p.wide) p.rip rfl rfl
  have sp : stackPtr a = stackPtr s + 8 := by change gpr a 4 = _; rw [ga]; rfl
  have q := p.toFrame.pop pa.ready pa.ip pa.mem sp
  obtain ⟨b,pb,sb⟩ := Launch.Machine.popFrame (c := ⟨0x18c9,[0x5b]⟩) q
    (pinned18c9 p.wide) 0x18ca 3 1 (op18c9 p.wide).step (op18c9 p.wide).writes rfl rfl rfl
  obtain ⟨c,pc,sc⟩ := Launch.Machine.popFrame (c := ⟨0x18ca,[0x5d]⟩) pb
    (pinned18ca p.wide) 0x18cb 5 1 (op18ca p.wide).step (op18ca p.wide).writes rfl rfl rfl
  have ha : At a 0x18c9 := pa.toAt
  have hb : At b 0x18ca := ⟨pb.mapped,pb.ready,pb.wide,pb.rip⟩
  have hc : At c 0x18cb := ⟨pc.mapped,pc.ready,pc.wide,pc.rip⟩
  have wb := AppFinish.single ha (op18c9 p.wide) ⟨ha.ip,q.bank.used.1⟩ (pinned18c9 p.wide)
    sb.step pb.rip (.same sb.mem)
  have wc := AppFinish.single hb (op18ca p.wide) ⟨hb.ip,pb.bank.used.1⟩ (pinned18ca p.wide)
    sc.step pc.rip (.same sc.mem)
  have limit : (stackTop c).toNat < memoryLimit Slot.Mem := by
    rw [pc.bank.top]
    exact Nat.lt_of_lt_of_le (by decide) p.wide
  obtain ⟨t,last⟩ := ret (pc.site (c := ⟨0x18cb,[0xc3]⟩) (pinned18cb p.wide)) pc.bank.used.1
    limit rfl rfl
  have ip := last.rip.trans pc.bank.top
  have wt := AppFinish.single hc (op18cb p.wide) ⟨⟨hc.ip,pc.bank.used.1⟩,limit⟩
    (pinned18cb p.wide) last.step ip (.same last.mem)
  have here : At t 0x1b97 := by
    refine ⟨?_,last.ready,p.wide,ip⟩
    intro i hi
    rw [last.mem]
    exact pc.mapped i hi
  refine ⟨t,pa.steps.join (wb.join (wc.join wt)),here,
    by rw [last.rsp,sc.rsp,sb.rsp,sp]; rfl,
    last.mem.trans (sc.mem.trans (sb.mem.trans pa.mem)),
    by rw [last.keep 3 (by decide),sc.keep 3 (by decide),sb.set],
    by rw [last.keep 5 (by decide),sc.set],?_⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
  rw [last.keep j (by simpa using hj.2.1),sc.keep j (by simpa using hj.2),
    sb.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hj.2.1,hj.1⟩),ga,setReg,ite_eq_right hj.2.1]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppFinish
