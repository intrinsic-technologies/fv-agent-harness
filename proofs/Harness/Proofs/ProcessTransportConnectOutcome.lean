import Harness.Proofs.ProcessTransportConnectWait
import Harness.Proofs.ProcessTransportConnectWrites

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {root s t u : X86.State σ} {top n : Nat} {vs : List Word} {pad : Word}
    {cfg : FilterConfig} {z : Socket}

abbrev connectSaved (root : X86.State σ) (pad : Word) (vs : List Word) : List Word :=
  pad :: gpr root 3 :: gpr root 14 :: gpr root 15 :: gpr root 5 :: pcAt 0x1568 :: vs

structure ConnectContext (root s : X86.State σ) : Prop where
  sp : stackPtr s + 40 = stackPtr root
  r12 : gpr s 12 = gpr root 12
  r13 : gpr s 13 = gpr root 13
  writes : ConnectWrites root s (stackPtr root).toNat

structure ConnectExit (root s t : X86.State σ) : Prop where
  path : CertWalk s t
  ready : ReadyToStep t
  rip : t.RIP = pcAt 0x1568
  sp : stackPtr t = stackPtr root + 8
  saved : Kept root t
  writes : ConnectWrites root t (stackPtr root).toNat

theorem ConnectContext.same (h : ConnectContext root s) (mem : t.external = s.external)
    (sp : stackPtr t = stackPtr s) (r12 : gpr t 12 = gpr s 12) (r13 : gpr t 13 = gpr s 13) :
    ConnectContext root t :=
  ⟨by rw [sp,h.sp],r12.trans h.r12,r13.trans h.r13,h.writes.join (.same mem)⟩

variable [StackModel σ]

theorem ConnectContext.fail (h : ConnectContext root s)
    (p : Fr s 0x3e4 n (connectSaved root pad vs)) :
    ∃ t, ConnectExit root s t ∧ gpr t 0 = 0xffffffff ∧ t.external = s.external := by
  obtain ⟨t,up,cert,ready,ip,fail,rbx,r14,r15,rbp,kept⟩ :=
    exitFailure p (Nat.lt_of_lt_of_le (by decide) p.wide)
  refine ⟨t,⟨cert rfl,ready,ip,?_,?_,h.writes.join (.same up.mem)⟩,fail,up.mem⟩
  · rw [up.rsp,← h.sp,BitVec.add_assoc]; rfl
  · intro j mem
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rbx
    · exact rbp
    · exact (kept 12 (by decide)).trans h.r12
    · exact (kept 13 (by decide)).trans h.r13
    · exact r14
    · exact r15

theorem ConnectContext.timeout [Separate σ] (h : ConnectContext root s)
    (room : globalEnd ≤ (stackPtr root).toNat) (access : GlobalAccess s)
    (p : Fr s 0x3cc n (connectSaved root pad vs)) :
    ∃ t, ConnectExit root s t ∧ gpr t 0 = 0xffffffff ∧
      memLoad t.external Global.state 32 = 4 ∧
      memLoad t.external 0x10002e000 64 = 0x10002761c := by
  obtain ⟨u,f⟩ := failConnect true p (access.write (by decide)) (access.write (by decide))
  have sp : stackPtr u = stackPtr s := f.keep 4 (by decide)
  have ctx : ConnectContext root u :=
    ⟨by rw [sp,h.sp],(f.keep 12 (by decide)).trans h.r12,(f.keep 13 (by decide)).trans h.r13,
      h.writes.join (f.protect room)⟩
  obtain ⟨t,done,fail,mem⟩ := ctx.fail f.frame
  exact ⟨t,⟨f.path.join done.path,done.ready,done.rip,done.sp,done.saved,done.writes⟩,
    fail,by rw [mem]; exact f.dead,by rw [mem]; exact f.reason⟩

theorem ConnectContext.established (h : ConnectContext root s)
    (p : Fr s 0x361 n (connectSaved root pad vs)) (online : CloseWait s cfg z) :
    ∃ t, ConnectExit root s t ∧ CloseWait t cfg z ∧ t.external = s.external ∧
      gpr t 0 = (if memLoad t.external Global.state 32 == 2 then 0 else 0xffffffff) := by
  obtain ⟨a,pa,ga,rcx⟩ := connectCheck ⟨p.mapped,p.ready,p.wide,p.rip⟩ (online.access.read (by decide))
  have state := online.socket.state
  rw [online.phase] at state
  have ne : memLoad s.external 0x10002f2c4 32 ≠ 1 := by
    change memLoad s.external 0x10002f2c4 32 = 2 ∨
      memLoad s.external 0x10002f2c4 32 = 3 ∨ memLoad s.external 0x10002f2c4 32 = 4 at state
    rcases state with e|e|e <;> rw [e] <;> decide
  rw [beq_eq_false_iff_ne.mpr ne] at pa
  obtain ⟨b,pb,gb⟩ := connectOutcome pa.toAt
  have path := pa.join pb
  have sp : stackPtr b = stackPtr s := by change gpr b 4 = _; rw [gb,ga]; rfl
  have q : Fr b 0x3e9 n (connectSaved root pad vs) :=
    ⟨pb.mapped,p.wide,pb.ready,pb.ip,p.bank.same sp path.mem⟩
  obtain ⟨t,up,cert,ready,ip,rbx,r14,r15,rbp,kept⟩ :=
    connectReturn q (Nat.lt_of_lt_of_le (by decide) p.wide)
  have mem := up.mem.trans path.mem
  refine ⟨t,⟨path.walk.join (cert rfl),ready,ip,?_,?_,h.writes.join (.same mem)⟩,
    online.same mem,mem,?_⟩
  · rw [up.rsp,sp,← h.sp,BitVec.add_assoc]; rfl
  · intro j member
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rbx
    · exact rbp
    · rw [kept 12 (by decide),gb,ga]; exact h.r12
    · rw [kept 13 (by decide),gb,ga]; exact h.r13
    · exact r14
    · exact r15
  · rw [kept 0 (by decide),gb,rcx,mem]
    rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport
