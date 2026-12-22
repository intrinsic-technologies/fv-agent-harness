import Harness.Proofs.ProcessTransportInitBody
import Harness.Proofs.ProcessTransportInitFill
import Harness.Proofs.ProcessTransportRecvBoundary

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline (WireFromTls)
open _root_.Harness.Proofs.Headline.Transport (Socket)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
local notation "Fr" => Launch.Machine.Frame

variable {s u v : Slot.CPU} {i j len : Nat} {ra : Word}
    {r : KernelRun} {k n t : Nat} {cfg : FilterConfig} {z : Socket}

structure Complete (s v : Slot.CPU) (len : Nat) : Prop where
  ready : ReadyToStep v
  ip : v.RIP = stackTop s
  sp : stackPtr v = stackPtr s + 8
  saved : Kept s v
  delta : Secure.Delta s v (stackPtr s).toNat
  flags : Secure.SameFlags s v
  same : SameTransport s v
  value : gpr v 0 = gpr s 7
  bytes : Resident v.external (gpr s 7) (List.replicate len 0)
  below : ∀ {x : Word} {bs : JobChannel.Bytes}, Resident s.external x bs →
    x.toNat + bs.length ≤ (gpr s 7).toNat → Resident v.external x bs

theorem Complete.abi (h : Complete s v len) {env : Secure.Environment Slot.Mem}
    {f : Secure.Foreign} (event : env.external f s v) : Secure.ForeignReturn env f s v :=
  ⟨event,h.ready,h.ip,h.sp,h.saved,h.delta,h.flags⟩

theorem Tail.complete (h : Tail s u len ra) (p : Fr s i 1 [ra])
    (room : Secure.globalEnd + 8 ≤ (stackPtr s).toNat)
    (obj : Object s len) (live : Slot.Backed s.external.ram)
    (limit : ra.toNat < memoryLimit Slot.Mem) (safe : SafeReturn ra) :
    ∃ v, CertWalk u v ∧ Complete s v len := by
  have dst : Object u len := by unfold Object; rw [h.arg]; exact obj
  have wr : WritableRange u (gpr u 7) len := by
    rw [h.arg]
    exact (obj.range live).move h.writes
  obtain ⟨v,result⟩ := fill h.frame (by rw [h.stack]; exact room)
    dst wr h.count h.zero limit safe
  have m := result.result
  have high : Secure.globalEnd ≤ (stackPtr s).toNat - 8 := by omega
  have delta := result.delta
  rw [h.stack] at delta
  have same := SameTransport.above h.writes (Nat.le_trans (by decide) high)
  refine ⟨v,m.walk,m.ready,m.ip.trans (h.frame.bank.top.trans p.bank.top.symm),?_,
    fun x keep => (m.saved x keep).trans (h.saved x keep),
    (Secure.Delta.stack h.writes high (Nat.le_refl _)).join delta,
    (Secure.flags_stack h.writes high).then result.flags,same.trans result.same,
    m.value.trans h.arg,?_,?_⟩
  · rw [m.sp,h.stack]
  · rw [← h.arg]
    exact m.bytes
  · intro x bs data low
    have endObj : (gpr s 7).toNat + len ≤ 0x100160678 := obj.2
    have bound : 0x100160678 ≤ Secure.globalEnd := by decide
    have fit := (stackPtr s).isLt
    have under : x.toNat + bs.length ≤ (stackPtr s).toNat - 8 := by omega
    have first := h.writes.resident data under (by omega)
    obtain ⟨a,spill,write⟩ := m.delta
    rw [h.stack] at spill
    rw [h.arg] at write
    exact write.resident (spill.resident first under (by omega)) low
      (Nat.le_of_lt (gpr s 7).isLt)

theorem Tail.run (h : Tail s u len ra) (p : Fr s i 1 [ra])
    (room : Secure.globalEnd + 8 ≤ (stackPtr s).toNat) (obj : Object s len)
    (cut : Horizon r k t) (view : ViewAt r k t) (forms : ExecutesForms r t)
    (link : Linked r k n t cfg z s)
    (limit : ra.toNat < memoryLimit Slot.Mem) (safe : SafeReturn ra) :
    WireFromTls r t ∨ ∃ m v, n < m ∧ Linked r k m t cfg z v ∧
      NoSend r (k+n) (k+m) ∧ Complete s v len := by
  rcases h.path.link cut view forms link with done | ⟨a,lt,next,quiet⟩
  · exact .inl done
  obtain ⟨v,path,post⟩ := h.complete p room obj (link.backed view) limit safe
  rcases next.walkQuiet cut (cut.simulates view forms) path with done | ⟨m,le,last,silent⟩
  · exact .inl done
  exact .inr ⟨m,v,Nat.lt_of_lt_of_le lt le,last,quiet.join silent,post⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
