import Harness.Proofs.ProcessTransportAppHandshakeRoute
import Harness.Proofs.ProcessAppSendActive

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {root s u : Slot.CPU} {i n : Nat} {vs : List Word}
local notation "Fr" => Launch.Machine.Frame

private theorem here (p : Fr s i n vs) : At s i :=
  ⟨p.mapped,p.ready,p.wide,p.rip⟩

private theorem restore (p : Fr s 0x160a 0 (startBank root (pcAt 0x1af5))) :
    ∃ t, AppSend.Path s t 0x1af5 ∧ Kept root t ∧ stackPtr t = stackPtr s + 56 ∧
      gpr t 0 = gpr s 0 := by
  obtain ⟨a0,p0,s0⟩ := Launch.Machine.popFrame p
    (c := ⟨0x160a,[0x5b]⟩) (pinned160a p.wide)
    0x160b 3 1 (op160a p.wide).step (op160a p.wide).writes rfl rfl rfl
  obtain ⟨a1,p1,s1⟩ := Launch.Machine.popFrame p0
    (c := ⟨0x160b,[0x41,0x5c]⟩) (pinned160b p.wide)
    0x160d 12 2 (op160b p.wide).step (op160b p.wide).writes rfl rfl rfl
  obtain ⟨a2,p2,s2⟩ := Launch.Machine.popFrame p1
    (c := ⟨0x160d,[0x41,0x5d]⟩) (pinned160d p.wide)
    0x160f 13 2 (op160d p.wide).step (op160d p.wide).writes rfl rfl rfl
  obtain ⟨a3,p3,s3⟩ := Launch.Machine.popFrame p2
    (c := ⟨0x160f,[0x41,0x5e]⟩) (pinned160f p.wide)
    0x1611 14 2 (op160f p.wide).step (op160f p.wide).writes rfl rfl rfl
  obtain ⟨a4,p4,s4⟩ := Launch.Machine.popFrame p3
    (c := ⟨0x1611,[0x41,0x5f]⟩) (pinned1611 p.wide)
    0x1613 15 2 (op1611 p.wide).step (op1611 p.wide).writes rfl rfl rfl
  obtain ⟨a5,p5,s5⟩ := Launch.Machine.popFrame p4
    (c := ⟨0x1613,[0x5d]⟩) (pinned1613 p.wide)
    0x1614 5 1 (op1613 p.wide).step (op1613 p.wide).writes rfl rfl rfl
  have bound : (stackTop a5).toNat < memoryLimit Slot.Mem := by
    rw [p5.bank.top]
    exact Nat.lt_of_lt_of_le (by decide) p.wide
  obtain ⟨t,last⟩ := ret (p5.site (c := ⟨0x1614,[0xc3]⟩) (pinned1614 p.wide)) p5.bank.used.1
    bound rfl rfl
  have ip := last.rip.trans p5.bank.top
  have final := p5.pop last.ready ip last.mem last.rsp
  have e0 := ServiceStep.ofStep (here p) (op160a p.wide)
    ⟨p.rip,p.bank.used.1⟩ (pinned160a p.wide) s0.step (flow := by rw [p0.rip]; decide)
  have e1 := ServiceStep.ofStep (here p0) (op160b p.wide)
    ⟨p0.rip,p0.bank.used.1⟩ (pinned160b p.wide) s1.step (flow := by rw [p1.rip]; decide)
  have e2 := ServiceStep.ofStep (here p1) (op160d p.wide)
    ⟨p1.rip,p1.bank.used.1⟩ (pinned160d p.wide) s2.step (flow := by rw [p2.rip]; decide)
  have e3 := ServiceStep.ofStep (here p2) (op160f p.wide)
    ⟨p2.rip,p2.bank.used.1⟩ (pinned160f p.wide) s3.step (flow := by rw [p3.rip]; decide)
  have e4 := ServiceStep.ofStep (here p3) (op1611 p.wide)
    ⟨p3.rip,p3.bank.used.1⟩ (pinned1611 p.wide) s4.step (flow := by rw [p4.rip]; decide)
  have e5 := ServiceStep.ofStep (here p4) (op1613 p.wide)
    ⟨p4.rip,p4.bank.used.1⟩ (pinned1613 p.wide) s5.step (flow := by rw [p5.rip]; decide)
  have e6 := ServiceStep.ofStep (here p5) (op1614 p.wide)
    ⟨⟨p5.rip,p5.bank.used.1⟩,bound⟩ (pinned1614 p.wide) last.step (flow := by rw [ip]; decide)
  have w0 := (AppSend.Path.start (here p)).next e0 p0.ready p0.rip s0.mem
  have w1 := w0.next e1 p1.ready p1.rip s1.mem
  have w2 := w1.next e2 p2.ready p2.rip s2.mem
  have w3 := w2.next e3 p3.ready p3.rip s3.mem
  have w4 := w3.next e4 p4.ready p4.rip s4.mem
  have w5 := w4.next e5 p5.ready p5.rip s5.mem
  refine ⟨t,w5.next e6 final.ready ip last.mem,?_,?_,?_⟩
  · intro j hj
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [last.keep 3 (by decide),s5.keep 3 (by decide),s4.keep 3 (by decide),
        s3.keep 3 (by decide),s2.keep 3 (by decide),s1.keep 3 (by decide),s0.set]
    · rw [last.keep 5 (by decide),s5.set]
    · rw [last.keep 12 (by decide),s5.keep 12 (by decide),s4.keep 12 (by decide),
        s3.keep 12 (by decide),s2.keep 12 (by decide),s1.set]
    · rw [last.keep 13 (by decide),s5.keep 13 (by decide),s4.keep 13 (by decide),
        s3.keep 13 (by decide),s2.set]
    · rw [last.keep 14 (by decide),s5.keep 14 (by decide),s4.keep 14 (by decide),s3.set]
    · rw [last.keep 15 (by decide),s5.keep 15 (by decide),s4.set]
  · rw [last.rsp,s5.rsp,s4.rsp,s3.rsp,s2.rsp,s1.rsp,s0.rsp]
    simp only [BitVec.add_assoc] <;> rfl
  · rw [last.keep 0 (by decide),s5.keep 0 (by decide),s4.keep 0 (by decide),
      s3.keep 0 (by decide),s2.keep 0 (by decide),s1.keep 0 (by decide),s0.keep 0 (by decide)]

theorem epiloguePath (p : Fr s 0x1604 0 [])
    (low : Binary.floor ≤ (stackPtr s + 24).toNat)
    (upper : Upper s (stackPtr s + 24) (startBank root (pcAt 0x1af5))) :
    ∃ t, AppSend.Path s t 0x1af5 ∧ Kept root t ∧ stackPtr t = stackPtr s + 80 ∧
      gpr t 0 = (dword s 3).setWidth 64 := by
  obtain ⟨a,pa,ga⟩ := (AppSend.Path.start (here p)).edit (op := op1604 p.wide) 0x1606 0
    ((dword s 3).setWidth 64) (pinned1604 p.wide) p.rip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1606 p.wide) 0x160a 4
    (gpr a 4 + 24) (pinned1606 p.wide) pa.ip rfl rfl
  have sp : stackPtr b = stackPtr s + 24 := by change gpr b 4 = _; rw [gb,ga]; rfl
  have q : Fr b 0x160a 0 (startBank root (pcAt 0x1af5)) := by
    refine ⟨pb.mapped,p.wide,pb.ready,pb.ip,?_,?_⟩
    · rw [sp]; exact low
    · rw [sp]; exact upper.move (.still (lo := 0) pb.mem) (Nat.zero_le _)
  obtain ⟨t,steps,kept,st,val⟩ := restore q
  refine ⟨t,pb.join steps,kept,?_,?_⟩
  · rw [st,sp,BitVec.add_assoc]; rfl
  · rw [val,gb,ga]; rfl

theorem epilogue (p : Fr s 0x1604 0 [])
    (low : Binary.floor ≤ (stackPtr s + 24).toNat)
    (upper : Upper s (stackPtr s + 24) (startBank root (pcAt 0x1af5))) :
    ∃ t, AppSend.CleanWalk s t ∧ At t 0x1af5 ∧ Kept root t ∧ stackPtr t = stackPtr s + 80 ∧
      t.external = s.external ∧ gpr t 0 = (dword s 3).setWidth 64 := by
  obtain ⟨t,path,kept,sp,val⟩ := epiloguePath p low upper
  exact ⟨t,path.clean,path.toAt,kept,sp,path.mem,val⟩

theorem returnStart (unsent : AppSend.UnsentWalk) : Return := by
  intro r k n t cfg z s root p view forms link start low upper
  obtain ⟨v,path,atV,regs,sp,mem,result⟩ := epilogue start low upper
  have openAt : AppSend.BeforeClose s.RIP := by rw [start.rip]; decide
  rcases unsent link p view forms path openAt with done | ⟨m,le,last,quiet,eq⟩
  · exact .inl done
  have moves : s.RIP ≠ v.RIP := by rw [start.rip,atV.ip]; decide
  have lt := Nat.lt_of_le_of_ne le (fun h => moves (congrArg (fun x : Slot.CPU => x.RIP) (eq h)))
  exact .inr ⟨m,v,lt,last,atV,regs,sp,mem,result,quiet⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
