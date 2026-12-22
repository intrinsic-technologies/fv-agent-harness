import Harness.Proofs.ProcessTransportRecvBegin

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t root a b u : X86.State σ} {n k : Nat} {vs : List Word}
    {z : Socket} {p : Peer} {cfg : FilterConfig}
    {env : Secure.Environment σ} {value : Clock.Reading}

variable {i j : Nat}

theorem Loop.move {lo hi : Nat} (h : Loop root s i vs)
    (f : Fr t j 36 (savedWords root vs)) (sp : stackPtr t = stackPtr s)
    (d : Binary.Change s t lo hi)
    (r13 : gpr t 13 = gpr s 13) (r14 : gpr t 14 = gpr s 14)
    (r15 : gpr t 15 = gpr s 15) : Loop root t j vs := by
  refine ⟨f,by rw [sp]; exact h.depth,r13.trans h.r13,?_,?_,?_,
    r14.trans h.pointer,r15.trans h.capacity⟩
  · rw [r14,r15]
    exact h.buf.move d
  · rw [r14]
    exact h.low
  · rw [Apart,r14,r15,sp]
    exact h.away

theorem Loop.readOnly (h : Loop root s i vs)
    (f : Fr t j 36 (savedWords root vs)) (mem : t.external = s.external)
    (kept : Keep s t [0,3]) : Loop root t j vs :=
  h.move f (kept 4 (by decide)) (.still (lo := 0) (hi := 0) mem)
    (kept 13 (by decide)) (kept 14 (by decide)) (kept 15 (by decide))

theorem Loop.poll [StackModel σ] [Separate σ] (h : Loop root s 0xe2c vs)
    (reach : Reach cfg z) (net : NetworkAt s cfg z p) :
    ∃ a, Direct s a 0x75d 0xe31 35 (savedWords root vs) ∧ NetworkAt a cfg z p := by
  obtain ⟨a,call⟩ := callPoll (n := 35) h.frame
  have floorA := call.frame.bank.free.low
  have depth := call.depth
  exact ⟨a,call,net.above reach call.delta
    (Nat.le_trans (by decide : 0x100060130 ≤ floor) (by omega))⟩

theorem Loop.polled {lo hi : Nat} (h : Loop root s 0xe2c vs)
    (call : Direct s a 0x75d 0xe31 35 (savedWords root vs))
    (ret : Fr t 0xe31 0 (savedWords root vs))
    (stack : stackPtr t = stackPtr a + 8)
    (kept : Kept a t) (d : Binary.Change a t lo hi) :
    Loop root t 0xe31 vs ∧ gpr t 3 = gpr s 3 ∧ gpr t 12 = gpr s 12 := by
  have sp : stackPtr t = stackPtr s := by
    rw [stack,← BitVec.toNat_inj,BitVec.toNat_add_of_lt]
    · exact call.depth
    · change (stackPtr a).toNat + 8 < 2^64
      rw [call.depth]
      exact (stackPtr s).isLt
  have delta : Binary.Change s t 0 (max (stackPtr s).toNat hi) :=
    (call.delta.expand (Nat.zero_le _) (Nat.le_max_left _ _)).then
      (d.expand (Nat.zero_le _) (Nat.le_max_right _ _))
  have free : Lower t (stackPtr t) 36 := by
    rw [sp]
    exact h.frame.bank.free.move delta
  have frame : Fr t 0xe31 36 (savedWords root vs) :=
    ⟨ret.mapped,ret.wide,ret.ready,ret.rip,free,ret.bank.used⟩
  have saved : Kept s t := by
    intro r hr
    have ok : ∀ r ∈ preserved, r ∉ ([4] : List Reg) := by decide
    exact (kept r hr).trans (call.kept r (ok r hr))
  exact ⟨h.move frame sp delta (saved 13 (by decide)) (saved 14 (by decide))
    (saved 15 (by decide)),saved 3 (by decide),saved 12 (by decide)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
