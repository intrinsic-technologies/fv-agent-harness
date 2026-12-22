import Harness.Proofs.ProcessTransportPollReceive
import Harness.Proofs.ProcessTransportPollClockReply
import Harness.Proofs.ProcessTransportCursorAccess

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t a b : X86.State σ} {n : Nat} {vs : List Word}
    {env : Environment σ}

structure RxBack (env : Environment σ) (s a b t : X86.State σ) (n : Nat) (vs : List Word) :
    Prop where
  frame : Fr t 0x797 n vs
  path : Mixed env s t [.syscall a b]
  cert : CertWalk b t
  saved : Kept s t
  sp : stackPtr t = stackPtr s
  result : gpr t 0 = gpr b 0
  rx : Binary.Change a t Global.rxf.toNat (Global.rxf.toNat+2048)
  delta : Binary.Change s t Global.rxf.toNat (stackPtr s).toNat

theorem RxIssue.resume [StackModel σ] [Separate σ] (q : RxIssue s a n vs)
    (p : Fr s 0x785 (n+2) vs) (edge : env.syscall a b)
    (ready : ReadyToStep b) (ip : b.RIP = pcAt 0xef5)
    (sp : stackPtr b = stackPtr a) (saved : Kept a b)
    (memory : Binary.Change a b (gpr a 7).toNat ((gpr a 7).toNat + (gpr a 6).toNat)) :
    ∃ t, RxBack env s a b t (n+2) vs := by
  rw [q.buffer,q.length] at memory
  change Binary.Change a b Global.rxf.toNat (Global.rxf.toNat+2048) at memory
  have bound : Global.rxf.toNat+2048 ≤ (stackPtr a).toNat :=
    Nat.le_trans (by decide : Global.rxf.toNat+2048 ≤ floor) q.frame.bank.free.low
  have mapped := q.frame.next memory (by decide)
  have h : At b 0xef5 := ⟨mapped,ready,p.wide,ip⟩
  have frame : Fr b 0xef5 n (gpr s 5 :: pcAt 0x797 :: vs) :=
    ⟨mapped,p.wide,ready,ip,q.frame.bank.next sp memory bound⟩
  obtain ⟨c,r,pc,pop⟩ := (h.site (pinnedef5 p.wide)).popReg frame.bank.used.1
    0xef6 5 1 (opef5 p.wide).step (opef5 p.wide).writes rfl rfl rfl
  have f := frame.pop r pc pop.mem pop.rsp
  have hc : At c 0xef6 := ⟨f.mapped,r,p.wide,pc⟩
  have limit : (stackTop c).toNat < memoryLimit σ := by
    rw [f.bank.top]
    exact Nat.lt_of_lt_of_le (by decide) p.wide
  obtain ⟨t,last⟩ := ret (hc.site (pinnedef6 p.wide)) f.bank.used.1 limit rfl rfl
  have first := CertStep.ofStep h (opef5 p.wide) ⟨h.ip,frame.bank.used.1⟩ (pinnedef5 p.wide)
    (by decide) (by rw [pc]; decide) pop.step
  have second := CertStep.ofStep hc (opef6 p.wide) ⟨⟨pc,f.bank.used.1⟩,limit⟩ (pinnedef6 p.wide)
    (by decide) (by rw [last.rip,f.bank.top]; decide) last.step
  have cert := CertWalk.cons first (.one second)
  have mixed : Mixed env a b [.syscall a b] :=
    .syscall q.frame.rip q.frame.ready q.frame.mapped pinnedef3 edge
  have depth := q.depth
  have st : stackPtr t = stackPtr s := by
    rw [last.rsp,pop.rsp,sp,BitVec.add_assoc]
    apply BitVec.eq_of_toNat_eq
    have := (stackPtr s).isLt
    change (stackPtr a + 16#64).toNat = _
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (16#64).toNat = 16 by rfl] <;> omega
  have rx : Binary.Change a t Global.rxf.toNat (Global.rxf.toNat+2048) :=
    memory.then (.still (last.mem.trans pop.mem))
  have delta : Binary.Change s t Global.rxf.toNat (stackPtr s).toNat :=
    (q.delta.expand (by omega) (Nat.le_refl _)).then (rx.expand (Nat.le_refl _) (by omega))
  have result := f.pop last.ready (last.rip.trans f.bank.top) last.mem last.rsp
  refine ⟨t,⟨result.mapped,p.wide,last.ready,result.rip,p.bank.next st delta (Nat.le_refl _)⟩,
    Mixed.prepend q.path.forget (mixed.append cert.forget),cert,?_,st,
    (last.keep 0 (by decide)).trans (pop.keep 0 (by decide)),rx,delta⟩
  intro j hj
  by_cases eq : j = 5
  · subst j
    rw [last.keep 5 (by decide),pop.set,frame.bank.top]
  have other : ∀ k ∈ preserved, k ≠ 5 → k ∉ ([4] : List Reg) ∧
      k ∉ ([4,5] : List Reg) ∧ k ∉ ([0,2,4,5,6,7] : List Reg) := by decide
  obtain ⟨x,y,z⟩ := other j hj eq
  rw [last.keep j x,pop.keep j y,saved j hj,q.kept j z]

open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem RxIssue.span {home : Window.Home} {pages : Window.Present}
    {start issue : Virtual.Cpu home pages}
    (q : RxIssue start issue n vs) (access : GlobalAccess start) :
    Window.Span pages (gpr issue 7).toNat (gpr issue 6).toNat := by
  rw [q.buffer,q.length]
  exact ((access.keep q.delta).write (x := Global.rxf) (n := 2048) (by decide)).safe

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
