import Harness.Proofs.ProcessTransportBioEntry

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {env : Environment σ}
    {n : Nat} {ra : Word} {reading : Clock.Reading}

structure Timeout (env : Environment σ) (root t : X86.State σ) (reading : Clock.Reading) : Prop where
  ready : ReadyToStep t
  rip : t.RIP = stackTop root
  sp : stackPtr t = stackPtr root + 8
  kept : Kept root t
  delta : Binary.Change root t ((stackPtr root).toNat - 72) (stackPtr root).toNat
  status : gpr t 0 = 0xffff9800
  sample : MonotonicSample env root t reading
  late : inTime reading.ns (memLoad root.external deadlineAddr 64)
    (memLoad root.external finishByAddr 64) = false

structure Dispatch (env : Environment σ) (root t : X86.State σ) (n : Nat)
    (ra : Word) (reading : Clock.Reading) : Prop where
  point : Launch.Machine.Frame t 0xc22 n (pcAt 0x166c :: saved root ra)
  sp : stackPtr t + 8 + 8 + 8 + 8 = stackPtr root
  dist : (stackPtr t).toNat + 32 = (stackPtr root).toNat
  pointer : gpr t 7 = gpr root 6
  length : gpr t 6 = gpr root 2
  bx : gpr t 3 = gpr root 2
  kept : ∀ r ∈ ([12,13,15] : List Reg), gpr t r = gpr root r
  delta : Binary.Change root t ((stackPtr root).toNat - 72) (stackPtr root).toNat
  sample : MonotonicSample env root t reading
  timely : inTime reading.ns (memLoad root.external deadlineAddr 64)
    (memLoad root.external finishByAddr 64) = true

variable [StackModel σ]

theorem Tested.timeout (h : Tested env root s n ra reading) (top : stackTop root = ra)
    (limit : ra.toNat < memoryLimit σ) (safe : SafeReturn ra)
    (late : inTime reading.ns (memLoad root.external deadlineAddr 64)
      (memLoad root.external finishByAddr 64) = false) :
    ∃ t, Timeout env root t reading ∧ CertWalk s t := by
  have a := h.args
  rw [late] at a
  obtain ⟨t,w,r,ip,sp,mem,ans,bx,bp,r14,k⟩ := leave a.point limit safe
  obtain ⟨x,y,go,rest⟩ := h.sample
  refine ⟨t,⟨r,ip.trans top.symm,by rw [sp,a.sp],?_,h.delta.then (.still mem),ans.trans h.status,
    ⟨x,y,go.append w.forget,rest⟩,late⟩,w⟩
  intro j hj
  simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  · exact bx
  · exact bp
  · exact (k 12 (by decide)).trans (a.kept 12 (by decide))
  · exact (k 13 (by decide)).trans (a.kept 13 (by decide))
  · exact r14
  · exact (k 15 (by decide)).trans (a.kept 15 (by decide))

variable [Separate σ]

theorem Tested.dispatch (h : Tested env root s (n+1) ra reading)
    (onTime : inTime reading.ns (memLoad root.external deadlineAddr 64)
      (memLoad root.external finishByAddr 64) = true) :
    ∃ t, Dispatch env root t n ra reading ∧ CertWalk s t := by
  have a := h.args
  rw [onTime] at a
  have p : Launch.Machine.Frame s 0x1661 (n+1) (saved root ra) := a.point
  obtain ⟨b,pb,gb⟩ := (CertPath.start (atFrame p)).edit (op := op1661 p.wide) 0x1664 7 (gpr s 14)
    (pinned1661 p.wide) p.rip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op1664 p.wide) 0x1667 6 (gpr b 3)
    (pinned1664 p.wide) pb.ip rfl rfl
  have sp : stackPtr c = stackPtr s := by change gpr c 4 = _; rw [gc,gb]; rfl
  have q := afterFrame p pc sp
  obtain ⟨t,call⟩ := pc.toAt.call q.bank.room 0xc22 0x166c 0xfffff5b6
    (pinned1667 p.wide) rfl rfl (by decide)
  obtain ⟨pt,dist,ch⟩ := pushed q call
  have size := a.dist
  rw [sp] at dist ch
  obtain ⟨x,y,go,rest⟩ := h.sample
  have cert := CertStep.ofStep pc.toAt (op1667 p.wide) ⟨pc.ip,q.bank.room⟩
    (pinned1667 p.wide) (by decide) (by rw [call.rip]; decide) call.step
  have walk := pc.walk.join (.one cert)
  refine ⟨t,⟨pt,by rw [call.sp,pushAddr,BitVec.sub_add_cancel,sp,a.sp],by omega,?_,?_,?_,?_,
    (h.delta.then (.still pc.mem)).then (ch.expand (by omega) (by omega)),
    ⟨x,y,go.append walk.forget,rest⟩,onTime⟩,walk⟩
  · rw [call.keep 7 (by decide),gc,gb]; exact a.pointer
  · rw [call.keep 6 (by decide),gc,gb]; exact a.length
  · rw [call.keep 3 (by decide),gc,gb]; exact a.length
  · intro j hj
    have disj : ∀ r ∈ ([12,13,15] : List Reg), r ∉ ([4] : List Reg) ∧ r ≠ 6 ∧ r ≠ 7 := by decide
    obtain ⟨h4,h6,h7⟩ := disj j hj
    rw [call.keep j h4,gc,gb,setReg,ite_eq_right h6,setReg,ite_eq_right h7,a.kept j hj]

theorem Asking.gate {a b x y : X86.State σ} (p : Launch.Machine.Frame s 0x1630 (n+9) [ra]) (limit : ra.toNat < memoryLimit σ) (safe : SafeReturn ra)
    (request : Asking s a b x n ra) (m : GlobalAccess s)
    (edge : env.syscall x y) (resp : Clock.Response x y reading) :
    ∃ t, CertWalk y t ∧ (Timeout env s t reading ∨ Dispatch env s t (n+5) ra reading) := by
  obtain ⟨_,h,w⟩ := request.test p m edge resp
  cases live : inTime reading.ns (memLoad s.external deadlineAddr 64)
      (memLoad s.external finishByAddr 64) with
  | true =>
    obtain ⟨t,ok,v⟩ := h.dispatch live
    exact ⟨t,w.join v,.inr ok⟩
  | false =>
    obtain ⟨t,fail,v⟩ := h.timeout p.bank.top limit safe live
    exact ⟨t,w.join v,.inl fail⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
