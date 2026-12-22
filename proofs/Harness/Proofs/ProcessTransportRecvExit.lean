import Harness.Proofs.ProcessTransportRecvDispatch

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

local notation "Fr" => Launch.Machine.Frame

structure Back (root s t : X86.State σ) (ra : Word) : Prop where
  path : CertWalk s t
  ready : ReadyToStep t
  rip : t.RIP = ra
  stack : stackPtr t = stackPtr root + 8
  mem : t.external = s.external
  kept : Kept root t

variable [StackModel σ] {r : X86.State σ}

theorem restore (p : Fr s 0x16f8 n (saved root ra))
    (limit : ra.toNat < memoryLimit σ) (safe : SafeReturn ra)
    (sp : stackPtr s + 8 + 8 + 8 = stackPtr root)
    (live : ∀ j ∈ ([12,13,15] : List Reg), gpr s j = gpr root j) :
    ∃ t, Back root s t ra ∧ gpr t 0 = gpr s 0 := by
  obtain ⟨t,path,ready,ip,stack,mem,ans,bx,bp,r14,keep⟩ := leave p limit safe
  refine ⟨t,⟨path,ready,ip,by rw [stack,sp],mem,?_⟩,ans⟩
  intro j hj
  simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  · exact bx
  · exact bp
  · exact (keep 12 (by decide)).trans (live 12 (by decide))
  · exact (keep 13 (by decide)).trans (live 13 (by decide))
  · exact r14
  · exact (keep 15 (by decide)).trans (live 15 (by decide))

theorem timeout (h : SavedArgs root s 0x16f8 n ra) (ans : gpr s 0 = 0xffff9800)
    (limit : ra.toNat < memoryLimit σ) (safe : SafeReturn ra) :
    ∃ t, Back root s t ra ∧ gpr t 0 = 0xffff9800 := by
  obtain ⟨t,d,k⟩ := restore h.point limit safe h.sp h.kept
  exact ⟨t,d,k.trans ans⟩

theorem ReceiveCall.returned (h : ReceiveCall root s r n ra)
    (limit : ra.toNat < memoryLimit σ) (safe : SafeReturn ra)
    (f : Fr t 0x16e4 0 (saved root ra))
    (stack : stackPtr t = stackPtr r + 8) (kept : Kept r t) :
    ∃ u, Back root t u ra := by
  obtain ⟨a,p,k⟩ := afterReceive ⟨f.mapped,f.ready,f.wide,f.rip⟩
  have sp : stackPtr a = stackPtr t := k 4 (by decide)
  have frame : Fr a 0x16f8 0 (saved root ra) :=
    ⟨p.mapped,p.wide,p.ready,p.ip,f.bank.same sp p.mem⟩
  have live : ∀ j ∈ ([12,13,15] : List Reg), gpr a j = gpr root j := by
    have split : ∀ j ∈ ([12,13,15] : List Reg), j ∉ ([0,1,2] : List Reg) ∧
        j ∈ preserved := by decide
    intro j hj
    exact (k j (split j hj).1).trans ((kept j (split j hj).2).trans (h.kept j hj))
  obtain ⟨u,back,_⟩ := restore frame limit safe (by rw [sp,stack,h.sp]) live
  exact ⟨u,p.walk.join back.path,back.ready,back.rip,back.stack,back.mem.trans p.mem,back.kept⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock
