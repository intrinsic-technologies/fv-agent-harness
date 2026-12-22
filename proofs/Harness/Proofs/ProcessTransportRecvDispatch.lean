import Harness.Proofs.ProcessTransportRecvGate

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure Bio

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ} {env : Environment σ}
    {n i j : Nat} {vs : List Word} {ra v : Word}

variable [StackModel σ] [Separate σ]
    {a b u : X86.State σ} {value : Clock.Reading}

structure ReceiveCall (root s t : X86.State σ) (n : Nat) (ra : Word) : Prop where
  path : CertWalk s t
  point : Launch.Machine.Frame t 0xddc n (pcAt 0x16e4 :: saved root ra)
  depth : (stackPtr t).toNat + 32 = (stackPtr root).toNat
  sp : stackPtr t + 8 + 8 + 8 + 8 = stackPtr root
  dst : gpr t 7 = gpr root 6
  cap : gpr t 6 = gpr root 2
  length : gpr t 3 = gpr root 2
  kept : ∀ j ∈ ([12,13,15] : List Reg), gpr t j = gpr root j
  delta : Binary.Change s t ((stackPtr s).toNat - 8) (stackPtr s).toNat

theorem callReceive (h : SavedArgs root s 0x16be (n+1) ra) :
    ∃ t, ReceiveCall root s t n ra := by
  have p := h.point
  obtain ⟨a,pa,dst,cap,k⟩ := arguments (Bio.atFrame p)
  have sp : stackPtr a = stackPtr s := k 4 (by decide)
  have q := Bio.afterFrame p pa sp
  obtain ⟨t,call⟩ := pa.toAt.call q.bank.room 0xddc 0x16e4 0xfffff6f8
    (pinned16df p.wide) rfl rfl (by decide)
  obtain ⟨pt,dist,ch⟩ := Bio.pushed q call
  have size := h.dist
  rw [sp] at dist ch
  have edge := CertStep.ofStep pa.toAt (op16df p.wide)
    ⟨pa.ip,q.bank.room⟩ (pinned16df p.wide) (by decide)
    (by rw [call.rip]; decide) call.step
  refine ⟨t,pa.walk.join (.one edge),pt,by omega,
    by rw [call.sp,pushAddr,BitVec.sub_add_cancel,sp,h.sp],?_,?_,?_,?_,
    (Binary.Change.still pa.mem).then ch⟩
  · rw [call.keep 7 (by decide),dst,h.pointer]
  · rw [call.keep 6 (by decide),cap,h.length]
  · rw [call.keep 3 (by decide),k 3 (by decide),h.length]
  intro j free
  have subset : ∀ j ∈ ([12,13,15] : List Reg), j ∉ ([4] : List Reg) ∧
      j ∉ ([0,1,2,6,7] : List Reg) := by decide
  obtain ⟨h4,hk⟩ := subset j free
  rw [call.keep j h4,k j hk,h.kept j free]

omit [StackModel σ] [Separate σ] in
private theorem preserveArgs (h : SavedArgs root s i n ra) (p : CertPath s t j)
    (k : Keep s t [0,1,2]) : SavedArgs root t j n ra := by
  have sp : stackPtr t = stackPtr s := k 4 (by decide)
  refine ⟨Bio.afterFrame h.point p sp,by rw [sp,h.sp],by rw [sp,h.dist],
    (k 3 (by decide)).trans h.length,(k 14 (by decide)).trans h.pointer,?_⟩
  intro r hr
  have sub : ∀ r ∈ ([12,13,15] : List Reg), r ∉ ([0,1,2] : List Reg) := by decide
  exact (k r (sub r hr)).trans (h.kept r hr)

theorem resume (h : SavedArgs root s 0x1692 n ra)
    (m : GlobalAccess s) (q : CertClockCall s t a 0x1697) (edge : env.syscall a b) (reply : Clock.Response a b value) :
    ∃ u, Mixed env s u [.syscall a b] ∧ CertWalk b u ∧
      Binary.Change s u ((stackPtr s).toNat-48) (stackPtr s).toNat ∧
      ((SavedArgs root u 0x16f8 n ra ∧ gpr u 0 = 0xffff9800) ∨
        SavedArgs root u 0x16be n ra) := by
  obtain ⟨v,back⟩ := q.resume h.point edge reply
  have fv := back.frame
  have av : SavedArgs root v 0x1697 n ra := by
    refine ⟨fv,by rw [back.sp,h.sp],by rw [back.sp,h.dist],
      (back.saved 3 (by decide)).trans h.length,(back.saved 14 (by decide)).trans h.pointer,?_⟩
    intro r ok
    have sub : ∀ r ∈ ([12,13,15] : List Reg), r ∈ preserved := by decide
    exact (back.saved r (sub r ok)).trans (h.kept r ok)
  obtain ⟨u,branch,k⟩ := gate fv (m.keep back.delta)
  rcases branch with ⟨p,err⟩|p
  · exact ⟨u,back.path.append p.walk.forget,back.cert.join p.walk,back.delta.then (.still p.mem),
      .inl ⟨preserveArgs av p k,err⟩⟩
  · exact ⟨u,back.path.append p.walk.forget,back.cert.join p.walk,back.delta.then (.still p.mem),
      .inr (preserveArgs av p k)⟩

omit [DataModel σ] [StackModel σ] [Separate σ] in
theorem afterReceive (p : At s 0x16e4) :
    ∃ t, CertPath s t 0x16f8 ∧ Keep s t [0,1,2] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op16e4 p.wide) 0x16e7 1 (gpr s 0)
    (pinned16e4 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,_⟩ := pa.plain (op := op16e7 p.wide) 0x16ea (pinned16e7 p.wide)
    pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op16ea p.wide) 0x16ef 2 0xffff9800
    (pinned16ea p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op16ef p.wide) 0x16f2 0
    ((if CoreTransfer.cond c 7 then dword c 2 else dword c 0).setWidth 64)
    (pinned16ef p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,_⟩ := pd.plain (op := op16f2 p.wide) 0x16f5 (pinned16f2 p.wide)
    pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.edit (op := op16f5 p.wide) 0x16f8 0
    ((if CoreTransfer.cond e 8 then dword e 2 else dword e 0).setWidth 64)
    (pinned16f5 p.wide) pe.ip rfl rfl
  refine ⟨t,pt,?_⟩
  intro r free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,ge,gd,gc,gb,ga]
  simp only [setReg,free.1,free.2.1,free.2.2,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock
