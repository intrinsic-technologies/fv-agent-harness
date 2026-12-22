import Harness.Proofs.Transport.ReceiveRoutineGate

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure Bio
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s t root : Slot.CPU} {n i j : Nat} {vs : List Word} {ra : Word}

local notation "Fr" => Launch.Machine.Frame

theorem popSaved (p : Launch.Machine.Frame s 0x16f8 n (saved root ra)) (limit : ra.toNat < memoryLimit Slot.Mem)
    (safe : SafeReturn ra) :
    ∃ t, Edges root s t ∧ ReadyToStep t ∧ t.RIP = ra ∧
      stackPtr t = stackPtr s + 8 + 8 + 8 + 8 ∧ t.external = s.external ∧
      gpr t 0 = gpr s 0 ∧ gpr t 3 = gpr root 3 ∧ gpr t 5 = gpr root 5 ∧
      gpr t 14 = gpr root 14 ∧ Keep s t [3,4,5,14] := by
  obtain ⟨a,pa,sa⟩ := Launch.Machine.popFrame p
    (c := ⟨0x16f8,[0x5b]⟩) (pinned16f8 p.wide)
    0x16f9 3 1 (op16f8 p.wide).step (op16f8 p.wide).writes rfl rfl rfl
  obtain ⟨b,pb,sb⟩ := Launch.Machine.popFrame pa
    (c := ⟨0x16f9,[0x41,0x5e]⟩) (pinned16f9 p.wide)
    0x16fb 14 2 (op16f9 p.wide).step (op16f9 p.wide).writes rfl rfl rfl
  obtain ⟨c,pc,sc⟩ := Launch.Machine.popFrame pb
    (c := ⟨0x16fb,[0x5d]⟩) (pinned16fb p.wide)
    0x16fc 5 1 (op16fb p.wide).step (op16fb p.wide).writes rfl rfl rfl
  obtain ⟨t,last⟩ := ret (pc.site (c := ⟨0x16fc,[0xc3]⟩) (pinned16fc p.wide)) pc.bank.used.1
    (by rw [pc.bank.top]; exact limit) rfl rfl
  have edge16f8 := CertStep.ofStep (atFrame p) (op16f8 p.wide)
    ⟨p.rip,p.bank.used.1⟩ (pinned16f8 p.wide) (by decide)
    (by rw [pa.rip]; decide) sa.step
  have edge16f9 := CertStep.ofStep (atFrame pa) (op16f9 p.wide)
    ⟨pa.rip,pa.bank.used.1⟩ (pinned16f9 p.wide) (by decide)
    (by rw [pb.rip]; decide) sb.step
  have edge16fb := CertStep.ofStep (atFrame pb) (op16fb p.wide)
    ⟨pb.rip,pb.bank.used.1⟩ (pinned16fb p.wide) (by decide)
    (by rw [pc.rip]; decide) sc.step
  have done := CertStep.ofStep (atFrame pc) (op16fc p.wide)
    ⟨⟨pc.rip,pc.bank.used.1⟩,by rw [pc.bank.top]; exact limit⟩ (pinned16fc p.wide)
    (by decide) (by rw [last.rip,pc.bank.top]; exact safe.edge 0x16fc) last.step
  refine ⟨t,Edges.cons (by rw [p.rip]; decide) edge16f8 (.still sa.mem)
    (.cons (by rw [pa.rip]; decide) edge16f9 (.still sb.mem)
      (.cons (by rw [pb.rip]; decide) edge16fb (.still sc.mem)
        (.one (by rw [pc.rip]; decide) done (.still last.mem)))),
    last.ready,last.rip.trans pc.bank.top,by rw [last.rsp,sc.rsp,sb.rsp,sa.rsp]; rfl,
    last.mem.trans (sc.mem.trans (sb.mem.trans sa.mem)),?_,?_,?_,?_,?_⟩
  · rw [last.keep 0 (by decide),sc.keep 0 (by decide),sb.keep 0 (by decide),sa.keep 0 (by decide)]
  · rw [last.keep 3 (by decide),sc.keep 3 (by decide),sb.keep 3 (by decide),sa.set]
  · rw [last.keep 5 (by decide),sc.set]
  · rw [last.keep 14 (by decide),sc.keep 14 (by decide),sb.set]
  intro j hj
  have disj : ∀ r : Reg, r ∉ ([3,4,5,14] : List Reg) →
      r ∉ ([4] : List Reg) ∧ r ∉ ([4,5] : List Reg) ∧
      r ∉ ([4,14] : List Reg) ∧ r ∉ ([4,3] : List Reg) := by decide
  obtain ⟨w,x,y,z⟩ := disj j hj
  rw [last.keep j w,sc.keep j x,sb.keep j y,sa.keep j z]

theorem restoreCaller (p : Fr s 0x16f8 n (saved root ra))
    (limit : ra.toNat < memoryLimit Slot.Mem) (safe : SafeReturn ra)
    (sp : stackPtr s + 8 + 8 + 8 = stackPtr root)
    (live : ∀ j ∈ ([12,13,15] : List Reg), gpr s j = gpr root j) :
    ∃ t, Edges root s t ∧ Back root s t ra := by
  obtain ⟨t,path,ready,ip,stack,mem,_,bx,bp,r14,keep⟩ := popSaved p limit safe
  refine ⟨t,path,path.walk,ready,ip,by rw [stack,sp],mem,?_⟩
  intro j hj
  simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  · exact bx
  · exact bp
  · exact (keep 12 (by decide)).trans (live 12 (by decide))
  · exact (keep 13 (by decide)).trans (live 13 (by decide))
  · exact r14
  · exact (keep 15 (by decide)).trans (live 15 (by decide))

theorem fromReceive : FromReceive := by
  intro root s r t ra h limit safe f stack kept
  obtain ⟨a,p,k⟩ := checkCount ⟨f.mapped,f.ready,f.wide,f.rip⟩
  have sp : stackPtr a = stackPtr t := k 4 (by decide)
  have frame : Fr a 0x16f8 0 (saved root ra) :=
    ⟨p.mapped,p.wide,p.ready,p.ip,f.bank.same sp p.mem⟩
  have live : ∀ j ∈ ([12,13,15] : List Reg), gpr a j = gpr root j := by
    have split : ∀ j ∈ ([12,13,15] : List Reg), j ∉ ([0,1,2] : List Reg) ∧
        j ∈ preserved := by decide
    intro j hj
    exact (k j (split j hj).1).trans ((kept j (split j hj).2).trans (h.kept j hj))
  obtain ⟨u,w,back⟩ := restoreCaller frame limit safe (by rw [sp,stack,h.sp]) live
  exact ⟨u,(p.edges root).join w,p.walk.join back.path,back.ready,back.rip,back.stack,
    back.mem.trans p.mem,back.kept⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock.Routine
