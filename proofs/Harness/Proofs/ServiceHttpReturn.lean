import Harness.Proofs.ServiceHttpDispatch

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Environment Mixed Delta Point MbedTlsContract NetTransportContract dataStart)
open ServiceElf.Ops

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {key body : Bytes}
    {i n : Nat} {ra : Word} {env : Environment σ} {first last : Bool}
    {answer : BitVec 32}

structure PostReturn (env : Environment σ) (root s t : X86.State σ) (ra : Word)
    (answer : BitVec 32) : Prop where
  path : ∃ es, Mixed env s t es
  finish : ∃ a, (∃ es, Mixed env s a es) ∧ PostFrame root a ra 0x1b5f ∧
    Released env a t ∧ dword a 3 = answer
  ready : ReadyToStep t
  rip : t.RIP = ra
  sp : stackPtr t = stackPtr root + 8
  saved : Kept root t
  result : gpr t 0 = answer.setWidth 64
  change : Binary.Change s t dataStart (stackPtr root).toNat
  keep : ∀ a, Application a → PhysicalMemory.read t.external a = PhysicalMemory.read s.external a
  erased : Resident t.external (localBase root) (List.replicate 1408 0)
  input : Resident t.external inBuf (List.replicate 16396 0)
  line : Resident t.external lineBuf (List.replicate 8193 0)

  fixed : Fixed s t
  arena : ArenaReady s → Secure.ZeroArena t.external

theorem PostReturn.prepend (r : PostReturn env root t u ra answer)
    (h : ∃ es, Mixed env s t es) (d : PostDelta s t n)
    (limit : n ≤ (stackPtr root).toNat) (transfer : ArenaReady s → ArenaReady t) : PostReturn env root s u ra answer := by
  obtain ⟨_,path⟩ := h
  obtain ⟨a,⟨_,before⟩,frame,rel,ans⟩ := r.finish
  obtain ⟨_,last⟩ := r.path
  exact ⟨⟨_,path.join last⟩,⟨a,⟨_,path.join before⟩,frame,rel,ans⟩,
    r.ready,r.rip,r.sp,r.saved,r.result,(d.widen limit).change.then r.change,
    fun x ok => (r.keep x ok).trans (d.keep x (Nat.le_trans (by decide) ok.1) ok.2),
    r.erased,r.input,r.line,d.fixed.join r.fixed,fun ready => r.arena (transfer ready)⟩

variable [Separate σ] [StackModel σ]

theorem finishAt (q : PostFrame root s ra 0x1b5f)
    (tls : MbedTlsContract env) (net : NetTransportContract env)
    (clock : Secure.ClockSource env) (target : ra.toNat < memoryLimit σ) :
    ∃ t, PostReturn env root s t ra (dword s 3) := by
  obtain ⟨t,h,ip,sp,kept,result⟩ :=
    finishReturn q.cleanup tls net clock q.ptr q.slotAddr q.upper target
  have := q.dist
  exact ⟨t,h.path,⟨s,⟨[],.walk ⟨0,.nil _⟩⟩,q,h,rfl⟩,h.ready,ip,sp,kept,result,
    h.change.expand (Nat.le_refl _) (by omega),h.kept,
    by rw [← q.sp,q.aligned]; exact h.header,h.input,h.line,h.fixed,h.arena⟩

theorem Dispatch.failed (d : Dispatch env root s t ra key body first last)
    (started : memLoad s.external Secure.startedAddr 8 = 1)
    (fail : (first && last) = false) (tls : MbedTlsContract env) (net : NetTransportContract env)
    (clock : Secure.ClockSource env) (target : ra.toNat < memoryLimit σ) :
    ∃ u, PostReturn env root s u ra 0 := by
  have res := d.result
  rw [fail] at res
  have p : PostFrame root t ra 0x1b5f ∧ gpr t 3 = 0 := res
  obtain ⟨u,r⟩ := finishAt p.1 tls net clock target
  have z : dword t 3 = 0 := by rw [dword,p.2]; rfl
  rw [z] at r
  obtain ⟨es,mix,_⟩ := d.trace
  have dist := p.1.dist
  rw [d.sp] at dist
  exact ⟨u,r.prepend ⟨es,mix⟩ (.tls d.delta) (by omega)
    (fun _ => .inl ((d.flags.byte (.inr (.inr rfl))).trans started))⟩

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
