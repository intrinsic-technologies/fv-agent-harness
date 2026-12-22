import Harness.Proofs.ServiceSecureCleanup
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

variable [StackModel σ] {ra bp bx : Word}

theorem enterFinish [Separate σ] (p : Point s 0x182c 9 [ra]) :
    ∃ t w, Point t 0x1832 6 [w,gpr s 3,gpr s 5,ra] ∧ Walk s t ∧
      Delta s t (stackPtr s).toNat ∧ stackPtr t + 8 + 8 + 8 = stackPtr s ∧
      (stackPtr t).toNat ≤ (stackPtr s).toNat ∧
      ∀ j ∈ preserved, j ≠ 5 → gpr t j = gpr s j := by
  obtain ⟨a,sa⟩ := (p.here.site (pinned182c p.wide)).pushReg p.bank.room
    0x182d 5 1 (op182c p.wide).step (op182c p.wide).writes rfl rfl rfl
  obtain ⟨pa,da,_,la⟩ := p.push sa
  obtain ⟨b,h,gb⟩ := pa.here.start.edit (op := op182d p.wide) 0x1830 5
    (gpr a 4) (pinned182d p.wide) pa.rip rfl rfl
  have sp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [gb]; rfl
  have pb := pa.after (.same h.mem) h.ready h.ip sp
  obtain ⟨c,sc⟩ := (pb.here.site (pinned1830 p.wide)).pushReg pb.bank.room
    0x1831 3 1 (op1830 p.wide).step (op1830 p.wide).writes rfl rfl rfl
  obtain ⟨pc,dc,_,lc⟩ := pb.push sc
  obtain ⟨t,st⟩ := (pc.here.site (pinned1831 p.wide)).pushReg pc.bank.room
    0x1832 0 1 (op1831 p.wide).step (op1831 p.wide).writes rfl rfl rfl
  obtain ⟨pt,dt,_,lt⟩ := pc.push st
  have bx' : gpr b 3 = gpr s 3 := by rw [gb]; exact sa.keep 3 (by decide)
  rw [bx'] at pt
  rw [sp] at lc
  refine ⟨t,_,pt,(walk_one sa.step).join (h.walk.join ((walk_one sc.step).join (walk_one st.step))),
    (da.join (.same h.mem)).join ((dc.join (dt.widen (by rw [sp]; omega))).widen
      (by rw [sp]; omega)),?_,by omega,?_⟩
  · rw [st.sp,pushAddr,BitVec.sub_add_cancel,sc.sp,pushAddr,BitVec.sub_add_cancel,
      sp,sa.sp,pushAddr,BitVec.sub_add_cancel]
  · intro j hj ne
    rw [singleKept st.keep j hj,singleKept sc.keep j hj,gb,setReg,ite_eq_right ne,
      singleKept sa.keep j hj]

theorem leaveFinish (p : Point s 0x18c5 6 [v,bx,bp,ra])
    (limit : ra.toNat < memoryLimit σ) :
    ∃ t, Walk s t ∧ ReadyToStep t ∧ t.RIP = ra ∧
      stackPtr t = stackPtr s + 8 + 8 + 8 + 8 ∧ t.external = s.external ∧
      gpr t 3 = bx ∧ gpr t 5 = bp ∧ Keep s t [3,4,5] := by
  obtain ⟨a,pa,ga⟩ := p.here.start.edit (op := op18c5 p.wide) 0x18c9 4
    (gpr s 4 + 8) (pinned18c5 p.wide) p.rip rfl rfl
  have sp : stackPtr a = stackPtr s + 8 := by change gpr a 4 = _; rw [ga]; rfl
  have q := p.toFrame.pop pa.ready pa.ip pa.mem sp
  obtain ⟨b,pb,sb⟩ := Launch.Machine.popFrame (c := ⟨0x18c9,[0x5b]⟩) q
    (pinned18c9 p.wide) 0x18ca 3 1 (op18c9 p.wide).step (op18c9 p.wide).writes rfl rfl rfl
  obtain ⟨c,pc,sc⟩ := Launch.Machine.popFrame (c := ⟨0x18ca,[0x5d]⟩) pb
    (pinned18ca p.wide) 0x18cb 5 1 (op18ca p.wide).step (op18ca p.wide).writes rfl rfl rfl
  obtain ⟨t,last⟩ := ret (pc.site (c := ⟨0x18cb,[0xc3]⟩) (pinned18cb p.wide)) pc.bank.used.1
    (by rw [pc.bank.top]; exact limit) rfl rfl
  refine ⟨t,pa.walk.join (sb.path.join (sc.path.join (walk_one last.step))),last.ready,
    last.rip.trans pc.bank.top,by rw [last.rsp,sc.rsp,sb.rsp,sp]; rfl,
    last.mem.trans (sc.mem.trans (sb.mem.trans pa.mem)),
    by rw [last.keep 3 (by decide),sc.keep 3 (by decide),sb.set],
    by rw [last.keep 5 (by decide),sc.set],?_⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
  rw [last.keep j (by simpa using hj.2.1),sc.keep j (by simpa using hj.2),
    sb.keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨hj.2.1,hj.1⟩),ga,setReg,ite_eq_right hj.2.1]

end JobChannel.HTTPS.Agent.ServiceElf.Secure
