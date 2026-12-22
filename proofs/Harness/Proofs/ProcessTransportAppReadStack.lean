import Harness.Proofs.ProcessTransportAppReadSegments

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

theorem pushedSame {v : Word} (p : Point s i (n+1) vs) (call : Pushed s u j v) :
    SameTransport s u := by
  have ch := Binary.store call.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  rw [← call.sp] at ch
  obtain ⟨pt,_,_,_⟩ := p.push call
  exact SameTransport.above ch (Nat.le_trans (by decide) pt.top)

theorem unchanged (mem : t.external = s.external) : SameTransport s t :=
  fun _ _ => by rw [mem]

theorem enter (p : Point s 0x178d 11 [pcAt 0x2368]) :
    ∃ t, Point t 0x1797 6 (readBank s (pcAt 0x2368)) ∧ Segment s t ∧ SameTransport s t ∧
      Delta s t (stackPtr s).toNat ∧ SameFlags s t ∧
      stackPtr t + 8 + 8 + 8 + 8 + 8 = stackPtr s ∧
      (stackPtr t).toNat+40 = (stackPtr s).toNat ∧ Keep s t [4,5] := by
  obtain ⟨a0,s0⟩ := (p.here.site (pinned178d p.wide)).pushReg p.bank.room
    0x178e 5 1 (op178d p.wide).step (op178d p.wide).writes rfl rfl rfl
  obtain ⟨p0,d0,f0,l0⟩ := p.push s0
  obtain ⟨b,hb,gb⟩ := (AppSend.Path.start p0.here).edit (op := op178e p.wide) 0x1791 5 (gpr a0 4)
    (pinned178e p.wide) p0.rip rfl rfl
  have sp : stackPtr b = stackPtr a0 := by change gpr b 4 = _; rw [gb]; rfl
  have pb := p0.after (.same hb.mem) hb.ready hb.ip sp
  obtain ⟨a1,s1⟩ := (pb.here.site (pinned1791 p.wide)).pushReg pb.bank.room
    0x1793 15 2 (op1791 p.wide).step (op1791 p.wide).writes rfl rfl rfl
  obtain ⟨p1,d1,f1,l1⟩ := pb.push s1
  have val1 : gpr b 15 = gpr s 15 := by
    rw [gb]; exact s0.keep 15 (by decide)
  rw [val1] at p1
  obtain ⟨a2,s2⟩ := (p1.here.site (pinned1793 p.wide)).pushReg p1.bank.room
    0x1795 14 2 (op1793 p.wide).step (op1793 p.wide).writes rfl rfl rfl
  obtain ⟨p2,d2,f2,l2⟩ := p1.push s2
  have val2 : gpr a1 14 = gpr s 14 := by
    rw [s1.keep 14 (by decide),gb]; exact s0.keep 14 (by decide)
  rw [val2] at p2
  obtain ⟨a3,s3⟩ := (p2.here.site (pinned1795 p.wide)).pushReg p2.bank.room
    0x1796 3 1 (op1795 p.wide).step (op1795 p.wide).writes rfl rfl rfl
  obtain ⟨p3,d3,f3,l3⟩ := p2.push s3
  have val3 : gpr a2 3 = gpr s 3 := by
    rw [s2.keep 3 (by decide),s1.keep 3 (by decide),gb]; exact s0.keep 3 (by decide)
  rw [val3] at p3
  obtain ⟨a4,s4⟩ := (p3.here.site (pinned1796 p.wide)).pushReg p3.bank.room
    0x1797 0 1 (op1796 p.wide).step (op1796 p.wide).writes rfl rfl rfl
  obtain ⟨p4,d4,f4,l4⟩ := p3.push s4
  have val4 : gpr a3 0 = gpr s 0 := by
    rw [s3.keep 0 (by decide),s2.keep 0 (by decide),s1.keep 0 (by decide),gb]; exact s0.keep 0 (by decide)
  rw [val4] at p4
  have dist : (stackPtr b).toNat = (stackPtr a0).toNat := congrArg BitVec.toNat sp
  have w0 := Segment.push p s0 <| ServiceStep.ofStep p.here (op178d p.wide) ⟨p.rip,p.bank.room⟩
    (pinned178d p.wide) s0.step (flow := by rw [s0.rip]; decide)
  have w1 := Segment.push pb s1 <| ServiceStep.ofStep pb.here (op1791 p.wide) ⟨pb.rip,pb.bank.room⟩
    (pinned1791 p.wide) s1.step (flow := by rw [s1.rip]; decide)
  have w2 := Segment.push p1 s2 <| ServiceStep.ofStep p1.here (op1793 p.wide) ⟨p1.rip,p1.bank.room⟩
    (pinned1793 p.wide) s2.step (flow := by rw [s2.rip]; decide)
  have w3 := Segment.push p2 s3 <| ServiceStep.ofStep p2.here (op1795 p.wide) ⟨p2.rip,p2.bank.room⟩
    (pinned1795 p.wide) s3.step (flow := by rw [s3.rip]; decide)
  have w4 := Segment.push p3 s4 <| ServiceStep.ofStep p3.here (op1796 p.wide) ⟨p3.rip,p3.bank.room⟩
    (pinned1796 p.wide) s4.step (flow := by rw [s4.rip]; decide)
  refine ⟨a4,p4,(((((w0.join (.ofPath hb)).join w1).join w2).join w3).join w4),
    (((((pushedSame p s0).trans (unchanged hb.mem)).trans (pushedSame pb s1)).trans
      (pushedSame p1 s2)).trans (pushedSame p2 s3)).trans (pushedSame p3 s4),
    (((((d0.join (.same hb.mem)).join (d1.widen (by omega))).join (d2.widen (by omega))).join (d3.widen (by omega))).join (d4.widen (by omega))),
    (((((f0.then (flags_same hb.mem)).then f1).then f2).then f3).then f4),?_,by omega,?_⟩
  · rw [s4.sp,pushAddr,BitVec.sub_add_cancel,s3.sp,pushAddr,BitVec.sub_add_cancel,s2.sp,pushAddr,BitVec.sub_add_cancel,s1.sp,pushAddr,BitVec.sub_add_cancel,sp,s0.sp,pushAddr,BitVec.sub_add_cancel]
  · intro j hj
    have ne4 : j ∉ ([4] : List Reg) := by simp at hj ⊢; exact hj.1
    have ne5 : j ≠ 5 := by simp at hj; exact hj.2
    rw [s4.keep j ne4,s3.keep j ne4,s2.keep j ne4,s1.keep j ne4,gb,setReg,ite_eq_right ne5,s0.keep j ne4]

theorem leave (p : Point s 0x1812 6 (readBank root (pcAt 0x2368))) :
    ∃ t, (∃ b, AppSend.CleanWalk s b ∧ b.RIP = pcAt 0x181e ∧ ServiceStep b t) ∧
      AppSend.Unchanged s t ∧ ReadyToStep t ∧ t.RIP = pcAt 0x2368 ∧ stackPtr t = stackPtr s + 8 + 8 + 8 + 8 + 8 + 8 ∧
      t.external = s.external ∧ gpr t 0 = (dword s 3).setWidth 64 ∧
      gpr t 3 = gpr root 3 ∧ gpr t 14 = gpr root 14 ∧ gpr t 15 = gpr root 15 ∧ gpr t 5 = gpr root 5 ∧
      Keep s t [0,4,3,14,15,5] := by
  obtain ⟨a,ha,ga⟩ := (AppSend.Path.start p.here).edit (op := op1812 p.wide) 0x1814 0
    ((dword s 3).setWidth 64) (pinned1812 p.wide) p.rip rfl rfl
  obtain ⟨b,hb,gb⟩ := ha.edit (op := op1814 p.wide) 0x1818 4
    (gpr a 4 + 8) (pinned1814 p.wide) ha.ip rfl rfl
  have sp : stackPtr b = stackPtr s + 8 := by change gpr b 4 = _; rw [gb,ga]; rfl
  have q := p.toFrame.pop hb.ready hb.ip hb.mem sp
  obtain ⟨a0,p0,s0⟩ := Launch.Machine.popFrame q
    (c := ⟨0x1818,[0x5b]⟩) (pinned1818 p.wide)
    0x1819 3 1 (op1818 p.wide).step (op1818 p.wide).writes rfl rfl rfl
  obtain ⟨a1,p1,s1⟩ := Launch.Machine.popFrame p0
    (c := ⟨0x1819,[0x41,0x5e]⟩) (pinned1819 p.wide)
    0x181b 14 2 (op1819 p.wide).step (op1819 p.wide).writes rfl rfl rfl
  obtain ⟨a2,p2,s2⟩ := Launch.Machine.popFrame p1
    (c := ⟨0x181b,[0x41,0x5f]⟩) (pinned181b p.wide)
    0x181d 15 2 (op181b p.wide).step (op181b p.wide).writes rfl rfl rfl
  obtain ⟨a3,p3,s3⟩ := Launch.Machine.popFrame p2
    (c := ⟨0x181d,[0x5d]⟩) (pinned181d p.wide)
    0x181e 5 1 (op181d p.wide).step (op181d p.wide).writes rfl rfl rfl
  obtain ⟨t,last⟩ := ret (p3.site (c := ⟨0x181e,[0xc3]⟩) (pinned181e p.wide)) p3.bank.used.1
    (by rw [p3.bank.top]; exact Nat.lt_of_lt_of_le (by decide) p.wide) rfl rfl
  have e0 := ServiceStep.ofStep (s := b) (i := 0x1818)
    ⟨q.mapped,q.ready,p.wide,q.rip⟩ (op1818 p.wide) ⟨q.rip,q.bank.used.1⟩
    (pinned1818 p.wide) s0.step (flow := by rw [p0.rip]; decide)
  have w0 := hb.next e0 p0.ready p0.rip s0.mem
  have e1 := ServiceStep.ofStep (s := a0) (i := 0x1819)
    ⟨p0.mapped,p0.ready,p.wide,p0.rip⟩ (op1819 p.wide) ⟨p0.rip,p0.bank.used.1⟩
    (pinned1819 p.wide) s1.step (flow := by rw [p1.rip]; decide)
  have w1 := w0.next e1 p1.ready p1.rip s1.mem
  have e2 := ServiceStep.ofStep (s := a1) (i := 0x181b)
    ⟨p1.mapped,p1.ready,p.wide,p1.rip⟩ (op181b p.wide) ⟨p1.rip,p1.bank.used.1⟩
    (pinned181b p.wide) s2.step (flow := by rw [p2.rip]; decide)
  have w2 := w1.next e2 p2.ready p2.rip s2.mem
  have e3 := ServiceStep.ofStep (s := a2) (i := 0x181d)
    ⟨p2.mapped,p2.ready,p.wide,p2.rip⟩ (op181d p.wide) ⟨p2.rip,p2.bank.used.1⟩
    (pinned181d p.wide) s3.step (flow := by rw [p3.rip]; decide)
  have w3 := w2.next e3 p3.ready p3.rip s3.mem
  have w4 := ServiceStep.ofStep (s := a3) (i := 0x181e)
    ⟨p3.mapped,p3.ready,p.wide,p3.rip⟩ (op181e p.wide)
    ⟨⟨p3.rip,p3.bank.used.1⟩,by rw [p3.bank.top]; exact Nat.lt_of_lt_of_le (by decide) p.wide⟩
    (pinned181e p.wide) last.step (flow := by rw [last.rip,p3.bank.top]; decide)
  have back := w3.next (j := 0x2368) w4 last.ready (last.rip.trans p3.bank.top) last.mem
  refine ⟨t,⟨a3,w3.clean,p3.rip,w4⟩,back.unchanged,
    last.ready,last.rip.trans p3.bank.top,
    by rw [last.rsp,s3.rsp,s2.rsp,s1.rsp,s0.rsp,sp]; rfl,
    (((((last.mem.trans s3.mem).trans s2.mem).trans s1.mem).trans s0.mem).trans hb.mem),
    by rw [last.keep 0 (by decide),s3.keep 0 (by decide),s2.keep 0 (by decide),s1.keep 0 (by decide),s0.keep 0 (by decide),gb,ga]; rfl,
    by rw [last.keep 3 (by decide),s3.keep 3 (by decide),s2.keep 3 (by decide),s1.keep 3 (by decide),s0.set],
    by rw [last.keep 14 (by decide),s3.keep 14 (by decide),s2.keep 14 (by decide),s1.set],
    by rw [last.keep 15 (by decide),s3.keep 15 (by decide),s2.set],
    by rw [last.keep 5 (by decide),s3.set],
    ?_⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
  rw [last.keep j (by simpa using hj.2.1),
    s3.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hj.2.1,hj.2.2.2.2.2⟩),
    s2.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hj.2.1,hj.2.2.2.2.1⟩),
    s1.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hj.2.1,hj.2.2.2.1⟩),
    s0.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hj.2.1,hj.2.2.1⟩),
    gb,ga]
  simp only [setReg,hj.1,hj.2.1,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
