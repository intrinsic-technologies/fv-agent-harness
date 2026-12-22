import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollRxReturn
import Harness.Proofs.ProcessTransportProtectedSyscall

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
attribute [local instance] SiteScope.noFill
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

theorem RxIssue.protectedResume [StackModel σ] [Separate σ] (q : RxIssue s a n vs)
    (p : Fr s 0x785 (n+2) vs) (edge : env.syscall a b)
    (ready : ReadyToStep b) (ip : b.RIP = pcAt 0xef5)
    (sp : stackPtr b = stackPtr a) (saved : Kept a b)
    (memory : Binary.Change a b (gpr a 7).toNat ((gpr a 7).toNat + (gpr a 6).toNat)) :
    ∃ t, PollWalk 0 b t ∧ RxBack env s a b t (n+2) vs := by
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
  have span : StableWalk 0 b t :=
    (StableWalk.still (top := 0) first.next pop.mem).join (.still second.next last.mem)
  refine ⟨t,⟨protectedSyscallReturn first second pop.mem last.mem pc (last.rip.trans f.bank.top),span⟩,
    ⟨result.mapped,p.wide,last.ready,result.rip,p.bank.next st delta (Nat.le_refl _)⟩,
    Mixed.prepend (CertWalk.forget (zone := SiteScope.all) q.path) (mixed.append cert.forget),
    CleanProtectedWalk.forgetWalk cert,?_,st,
    (last.keep 0 (by decide)).trans (pop.keep 0 (by decide)),rx,delta⟩
  intro j hj
  by_cases eq : j = 5
  · subst j
    rw [last.keep 5 (by decide),pop.set,frame.bank.top]
  have other : ∀ k ∈ preserved, k ≠ 5 → k ∉ ([4] : List Reg) ∧
      k ∉ ([4,5] : List Reg) ∧ k ∉ ([0,2,4,5,6,7] : List Reg) := by decide
  obtain ⟨x,y,z⟩ := other j hj eq
  rw [last.keep j x,pop.keep j y,saved j hj,q.kept j z]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
