import Harness.Proofs.ProcessAppSendStack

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

private theorem atFrame {i : Nat} (p : Launch.Machine.Frame s i n vs) : At s i :=
  ⟨p.mapped,p.ready,p.wide,p.rip⟩

variable {ra : Word}

theorem leaveDetailed (p : Secure.Point s 0x177c 6 (sendBank root ra))
    (limit : ra.toNat < memoryLimit Slot.Mem) (safe : SafeReturn ra) (clean : QuietSite ra) :
    ∃ t, CleanWalk s t ∧ ReadyToStep t ∧ t.RIP = ra ∧ stackPtr t = stackPtr s + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 ∧
      t.external = s.external ∧ gpr t 0 = (dword s 3).setWidth 64 ∧
      gpr t 3 = gpr root 3 ∧ gpr t 12 = gpr root 12 ∧ gpr t 13 = gpr root 13 ∧ gpr t 14 = gpr root 14 ∧ gpr t 15 = gpr root 15 ∧ gpr t 5 = gpr root 5 ∧
      Keep s t [0,4,3,12,13,14,15,5] ∧ (OrdinaryTarget ra → Unchanged s t) := by
  obtain ⟨a,ha,ga⟩ := (Path.start p.here).edit (op := op177c p.wide) 0x177e 0
    ((dword s 3).setWidth 64) (pinned177c p.wide) p.rip rfl rfl
  obtain ⟨b,hb,gb⟩ := ha.edit (op := op177e p.wide) 0x1782 4
    (gpr a 4 + 8) (pinned177e p.wide) ha.ip rfl rfl
  have sp : stackPtr b = stackPtr s + 8 := by change gpr b 4 = _; rw [gb,ga]; rfl
  have q := p.toFrame.pop hb.ready hb.ip hb.mem sp
  obtain ⟨a0,p0,s0⟩ := Launch.Machine.popFrame q
    (c := ⟨0x1782,[0x5b]⟩) (pinned1782 p.wide)
    0x1783 3 1 (op1782 p.wide).step (op1782 p.wide).writes rfl rfl rfl
  obtain ⟨a1,p1,s1⟩ := Launch.Machine.popFrame p0
    (c := ⟨0x1783,[0x41,0x5c]⟩) (pinned1783 p.wide)
    0x1785 12 2 (op1783 p.wide).step (op1783 p.wide).writes rfl rfl rfl
  obtain ⟨a2,p2,s2⟩ := Launch.Machine.popFrame p1
    (c := ⟨0x1785,[0x41,0x5d]⟩) (pinned1785 p.wide)
    0x1787 13 2 (op1785 p.wide).step (op1785 p.wide).writes rfl rfl rfl
  obtain ⟨a3,p3,s3⟩ := Launch.Machine.popFrame p2
    (c := ⟨0x1787,[0x41,0x5e]⟩) (pinned1787 p.wide)
    0x1789 14 2 (op1787 p.wide).step (op1787 p.wide).writes rfl rfl rfl
  obtain ⟨a4,p4,s4⟩ := Launch.Machine.popFrame p3
    (c := ⟨0x1789,[0x41,0x5f]⟩) (pinned1789 p.wide)
    0x178b 15 2 (op1789 p.wide).step (op1789 p.wide).writes rfl rfl rfl
  obtain ⟨a5,p5,s5⟩ := Launch.Machine.popFrame p4
    (c := ⟨0x178b,[0x5d]⟩) (pinned178b p.wide)
    0x178c 5 1 (op178b p.wide).step (op178b p.wide).writes rfl rfl rfl
  obtain ⟨t,last⟩ := ret (p5.site (c := ⟨0x178c,[0xc3]⟩) (pinned178c p.wide)) p5.bank.used.1
    (by rw [p5.bank.top]; exact limit) rfl rfl
  obtain ⟨a0step,edge0,site0⟩ := stackEdge (atFrame q) (op1782 p.wide) ⟨q.rip,q.bank.used.1⟩
    (pinned1782 p.wide) s0.step p0.rip
  obtain ⟨a1step,edge1,site1⟩ := stackEdge (atFrame p0) (op1783 p.wide) ⟨p0.rip,p0.bank.used.1⟩
    (pinned1783 p.wide) s1.step p1.rip
  obtain ⟨a2step,edge2,site2⟩ := stackEdge (atFrame p1) (op1785 p.wide) ⟨p1.rip,p1.bank.used.1⟩
    (pinned1785 p.wide) s2.step p2.rip
  obtain ⟨a3step,edge3,site3⟩ := stackEdge (atFrame p2) (op1787 p.wide) ⟨p2.rip,p2.bank.used.1⟩
    (pinned1787 p.wide) s3.step p3.rip
  obtain ⟨a4step,edge4,site4⟩ := stackEdge (atFrame p3) (op1789 p.wide) ⟨p3.rip,p3.bank.used.1⟩
    (pinned1789 p.wide) s4.step p4.rip
  obtain ⟨a5step,edge5,site5⟩ := stackEdge (atFrame p4) (op178b p.wide) ⟨p4.rip,p4.bank.used.1⟩
    (pinned178b p.wide) s5.step p5.rip
  have retStep := ServiceStep.ofStep (atFrame p5) (op178c p.wide)
    ⟨⟨p5.rip,p5.bank.used.1⟩,by rw [p5.bank.top]; exact limit⟩
    (pinned178c p.wide) last.step
    (flow := by rw [last.rip,p5.bank.top]; exact (safe.edge 0x178c).2.2)
  have w := CleanWalk.one retStep (by rw [last.rip,p5.bank.top]; exact clean)
  have restore : OrdinaryTarget ra → Unchanged s t := by
    intro target
    have done : OrdinaryTarget t.RIP := by rw [last.rip,p5.bank.top]; exact target
    exact hb.unchanged.join (.cons edge0 s0.mem site0 (.cons edge1 s1.mem site1
      (.cons edge2 s2.mem site2 (.cons edge3 s3.mem site3 (.cons edge4 s4.mem site4
        (.cons edge5 s5.mem site5 (.cons retStep last.mem done (.nil _))))))))
  refine ⟨t,(((((((hb.clean.join a0step).join a1step).join a2step).join a3step).join a4step).join a5step).join w),last.ready,last.rip.trans p5.bank.top,
    by rw [last.rsp,s5.rsp,s4.rsp,s3.rsp,s2.rsp,s1.rsp,s0.rsp,sp]; rfl,
    (((((((last.mem.trans s5.mem).trans s4.mem).trans s3.mem).trans s2.mem).trans s1.mem).trans s0.mem).trans hb.mem),
    by rw [last.keep 0 (by decide),s5.keep 0 (by decide),s4.keep 0 (by decide),s3.keep 0 (by decide),s2.keep 0 (by decide),s1.keep 0 (by decide),s0.keep 0 (by decide),gb,ga]; rfl,
    by rw [last.keep 3 (by decide),s5.keep 3 (by decide),s4.keep 3 (by decide),s3.keep 3 (by decide),s2.keep 3 (by decide),s1.keep 3 (by decide),s0.set],
    by rw [last.keep 12 (by decide),s5.keep 12 (by decide),s4.keep 12 (by decide),s3.keep 12 (by decide),s2.keep 12 (by decide),s1.set],
    by rw [last.keep 13 (by decide),s5.keep 13 (by decide),s4.keep 13 (by decide),s3.keep 13 (by decide),s2.set],
    by rw [last.keep 14 (by decide),s5.keep 14 (by decide),s4.keep 14 (by decide),s3.set],
    by rw [last.keep 15 (by decide),s5.keep 15 (by decide),s4.set],
    by rw [last.keep 5 (by decide),s5.set],
    ?_,restore⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
  rw [last.keep j (by simpa using hj.2.1),
    s5.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hj.2.1,hj.2.2.2.2.2.2.2⟩),
    s4.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hj.2.1,hj.2.2.2.2.2.2.1⟩),
    s3.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hj.2.1,hj.2.2.2.2.2.1⟩),
    s2.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hj.2.1,hj.2.2.2.2.1⟩),
    s1.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hj.2.1,hj.2.2.2.1⟩),
    s0.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hj.2.1,hj.2.2.1⟩),
    gb,ga]
  simp only [setReg,hj.1,hj.2.1,ite_false]

theorem leave (p : Secure.Point s 0x177c 6 (sendBank root ra))
    (limit : ra.toNat < memoryLimit Slot.Mem) (safe : SafeReturn ra) (clean : QuietSite ra) :
    ∃ t, CleanWalk s t ∧ ReadyToStep t ∧ t.RIP = ra ∧ stackPtr t = stackPtr s + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 ∧
      t.external = s.external ∧ gpr t 0 = (dword s 3).setWidth 64 ∧
      gpr t 3 = gpr root 3 ∧ gpr t 12 = gpr root 12 ∧ gpr t 13 = gpr root 13 ∧ gpr t 14 = gpr root 14 ∧ gpr t 15 = gpr root 15 ∧ gpr t 5 = gpr root 5 ∧
      Keep s t [0,4,3,12,13,14,15,5] := by
  obtain ⟨t,path,ready,ip,sp,mem,ans,bx,g12,g13,g14,g15,bp,keep,_⟩ :=
    leaveDetailed p limit safe clean
  exact ⟨t,path,ready,ip,sp,mem,ans,bx,g12,g13,g14,g15,bp,keep⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
