import Harness.Proofs.ProcessTransportConnectEntry
import Harness.Proofs.ProcessTransportConnectGuards
import Harness.Proofs.ProcessTransportCursorAccess
import Harness.Proofs.ServiceElfClock

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t a b : X86.State σ} {n : Nat} {vs : List Word} {env : Environment σ}

structure RandomBack (env : Environment σ) (s a b t : X86.State σ) (n : Nat)
    (vs : List Word) : Prop where
  path : Mixed env s t [.syscall a b]
  after : CertWalk b t
  frame : ∃ x, Fr t (if !(gpr b 0 == 6) then 0x3b7 else 0x2cf) n
    (x :: gpr s 3 :: gpr s 14 :: gpr s 15 :: gpr s 5 :: vs)
  depth : (stackPtr t).toNat + 40 = (stackPtr s).toNat
  delta : Binary.Change s t (stackPtr t).toNat (stackPtr s).toNat
  port : gpr t 5 + (-30#64) = stackPtr t + 2
  seq : gpr t 5 + (-28#64) = stackPtr t + 4
  timeout : gpr t 3 = gpr s 7
  resend : gpr t 14 = 0
  saved : ∀ j ∈ preserved, j ≠ 3 → j ≠ 5 → j ≠ 14 → gpr t j = gpr s j

theorem RandomRequest.resume [Separate σ] (r : RandomRequest s a n vs)
    (edge : env.syscall a b) (ready : ReadyToStep b) (ip : b.RIP = pcAt 0x2c5)
    (sp : stackPtr b = stackPtr a) (saved : Kept a b)
    (change : Binary.Change a b (gpr a 7).toNat ((gpr a 7).toNat+6)) :
    ∃ t, RandomBack env s a b t n vs := by
  have limit := (stackPtr s).isLt
  have size := r.depth
  have off : (gpr a 7).toNat = (stackPtr a).toNat + 2 := by
    rw [r.buffer,BitVec.toNat_add_of_lt] <;> simp only [show (2 : Word).toNat = 2 by rfl] <;> omega
  have high : (stackPtr a + 8).toNat = (stackPtr a).toNat + 8 := by
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
  have low : 0x100300000 ≤ (stackPtr a).toNat := r.frame.bank.free.low
  have code := r.frame.next change (by change 0x100026d6b ≤ _; omega)
  have bank : Bank b n (memLoad b.external (stackPtr b) 64 ::
      gpr s 3 :: gpr s 14 :: gpr s 15 :: gpr s 5 :: vs) := by
    refine ⟨?_,?_,rfl,?_⟩
    · rw [sp]; exact r.frame.bank.free.move change
    · rw [sp]; exact change.read r.frame.bank.used.1
    · rw [sp]; exact r.frame.bank.used.2.2.move change (by omega)
  have syscall : Mixed env a b [.syscall a b] :=
    .syscall r.frame.rip r.frame.ready r.frame.mapped pinned2c3 edge
  obtain ⟨t,pt,gt⟩ := randomResult ⟨code,ready,r.frame.wide,ip⟩
  have st : stackPtr t = stackPtr b := congrFun gt 4
  have bp : gpr t 5 = stackPtr t + 32 := by rw [gt,saved 5 (by decide),r.bp,st,sp]
  refine ⟨t,Mixed.prepend r.path.forget (syscall.append pt.walk.forget),pt.walk,
    ⟨_,pt.mapped,pt.wide,pt.ready,pt.ip,bank.same st pt.mem⟩,
    by rw [st,sp]; exact size,?_,?_,?_,?_,?_,?_⟩
  · rw [st,sp]
    exact (r.delta.then (change.expand (by omega) (by omega))).then (.still pt.mem)
  · rw [bp,BitVec.add_assoc]; rfl
  · rw [bp,BitVec.add_assoc]; rfl
  · rw [gt,saved 3 (by decide),r.timeout]
  · rw [gt,saved 14 (by decide),r.resend]
  · intro j ok ne3 ne5 ne14
    have keep : ∀ k ∈ preserved, k ≠ 3 → k ≠ 5 → k ≠ 14 →
        k ∉ ([0,2,3,4,5,6,7,14] : List Reg) := by decide
    rw [gt,saved j ok,r.keep j (keep j ok ne3 ne5 ne14)]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
