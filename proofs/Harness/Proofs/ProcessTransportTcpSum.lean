import Harness.Proofs.ProcessTransportSum

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open JobChannel.Network.TCP Kernel.Spec.PacketFilter

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

structure TcpInput (s : X86.State σ) (bs : Bytes) : Prop where
  bytes : Suffix s (tcpPtr s) bs
  bound : (gpr s 12).toNat ≤ 1480
  start : 35 ≤ (gpr s 1).toNat
  cursor : (gpr s 1).toNat + bs.length = (gpr s 12).toNat + 35
  parity : (gpr s 2).toNat % 2 = bs.length % 2

theorem tcpIteration : PairRule (TcpInput (σ := σ)) 0x678 0x697 0 [0,1,6] := by
  intro s a b tail p h
  obtain ⟨u,pu,vu,ku⟩ := tcpPair p h.bytes.pair
  obtain ⟨t,pt,next,kt⟩ := tcpNext pu.toAt
  have start := h.start
  have bound := h.bound
  have cursor := h.cursor
  simp only [List.length_cons] at cursor
  have test : ((gpr u 1 + (-32#64)).toNat < (gpr u 12).toNat) ↔ 2 ≤ tail.length := by
    rw [ku 1 (by decide), ku 12 (by decide),← BitVec.sub_eq_add_neg]
    rw [BitVec.toNat_sub_of_le (by change 32 ≤ (gpr s 1).toNat; omega)]
    change (gpr s 1).toNat - 32 < (gpr s 12).toNat ↔ _
    omega
  simp only [test] at pt
  rw [ku 1 (by decide)] at next
  have kept : Keep s t [0,1,6] := by
    intro j free
    have prop : ∀ r : Reg, r ∉ ([0,1,6] : List Reg) →
        r ∉ ([1,6] : List Reg) ∧ r ∉ ([0,6] : List Reg) := by decide
    obtain ⟨x,y⟩ := prop j free
    rw [kt j x,ku j y]
  have jump : tcpPtr t = tcpPtr s + 2 := by
    rw [tcpPtr,tcpPtr,next,kept 15 (by decide)]
    exact indexAdvance _ _ _
  have amount : (gpr t 1).toNat = (gpr s 1).toNat + 2 := by
    rw [next,BitVec.toNat_add]
    change ((gpr s 1).toNat + 2) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨t,pu.join pt,?_,⟨h.bytes.next (pt.mem.trans pu.mem) jump,
    by rw [kept 12 (by decide)]; exact bound,by omega,?_,?_⟩,kept⟩
  · have same : dword t 0 = dword u 0 := by unfold dword; rw [kt 0 (by decide)]
    rw [same,vu,packetWord h.bytes.stored]
  · rw [kept 12 (by decide)]
    omega
  · rw [kept 2 (by decide),h.parity]
    simp only [List.length_cons]
    omega

theorem tcpComplete {bs : Bytes} (p : At s 0x697) (h : TcpInput s bs) (tiny : bs.length < 2) :
    ∃ t, CertPath s t 0x6a7 ∧ dword t 0 = dword s 0 + BitVec.ofNat 32 (total bs) ∧
      Keep s t [0,1,6] := by
  have parity := h.parity.trans (Nat.mod_eq_of_lt tiny)
  have data : ∀ a, bs = [a] → DataReadable s (lastOctet s) 1 ∧
      PhysicalMemory.read s.external (lastOctet s) = some a := by
    intro a one
    subst bs
    have cursor := h.cursor
    have bound := h.bound
    have index : gpr s 1 = gpr s 12 + 34 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add]
      change (gpr s 1).toNat = ((gpr s 12).toNat + 34) % 2^64
      simp only [List.length_cons,List.length_nil] at cursor
      omega
    have addr : lastOctet s = tcpPtr s := by
      rw [lastOctet,tcpPtr,index,BitVec.add_assoc (gpr s 12) 34,
        BitVec.add_comm (34 : Word),← BitVec.add_assoc (gpr s 12) _ 34]
      rw [BitVec.add_assoc (gpr s 12 + (gpr s 15 <<< 0)) 34]
      rfl
    have rd := h.bytes.read 0 1 (by simp) (by simp) (by simp)
    have val := h.bytes.stored 0 (by simp)
    rw [bump_zero] at rd val
    rw [addr]
    exact ⟨rd,val⟩
  obtain ⟨t,pt,vt,kt⟩ := tcpTail p parity data
  refine ⟨t,pt,vt,?_⟩
  intro j free
  have prop : ∀ r : Reg, r ∉ ([0,1,6] : List Reg) → r ∉ ([0,1] : List Reg) := by decide
  exact kt j (prop j free)

theorem tcpSum {bs : Bytes} (p : At s 0x678) (h : TcpInput s bs) (len : 2 ≤ bs.length) :
    ∃ t, CertPath s t 0x6a7 ∧ dword t 0 = dword s 0 + BitVec.ofNat 32 (total bs) ∧
      Keep s t [0,1,6] :=
  addPairs tcpIteration tcpComplete p h len

end JobChannel.HTTPS.Agent.ServiceElf.Transport
