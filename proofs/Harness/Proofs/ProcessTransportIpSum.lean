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

structure IpInput (s : X86.State σ) (bs : Bytes) : Prop where
  bytes : Suffix s (ipPtr s) bs
  bound : bs.length ≤ 20
  even : bs.length % 2 = 0
  cursor : gpr s 8 + BitVec.ofNat 64 bs.length = 18

theorem ipIteration : PairRule (IpInput (σ := σ)) 0x50e 0x527 7 [7,1,8] := by
  intro s a b tail p h
  obtain ⟨u,pu,vu,ku⟩ := ipPair p h.bytes.pair
  obtain ⟨t,pt,next,kt⟩ := ipNext pu.toAt
  have bound := h.bound
  have even := h.even
  have cursor := h.cursor
  simp only [List.length_cons] at bound even cursor
  have pos : gpr s 8 + 2 + BitVec.ofNat 64 tail.length = 18 := by
    rw [BitVec.add_assoc,BitVec.add_comm (2 : Word)]
    change gpr s 8 + (BitVec.ofNat 64 tail.length + BitVec.ofNat 64 2) = _
    rw [← BitVec.ofNat_add]
    exact cursor
  have test : ((gpr u 8 + 2).toNat < 18) ↔ 2 ≤ tail.length := by
    rw [ku 8 (by decide)]
    have raw : gpr s 8 + 2 = 18 - BitVec.ofNat 64 tail.length := by
      rw [← pos,BitVec.add_sub_cancel]
    have small : (BitVec.ofNat 64 tail.length).toNat = tail.length := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rw [raw,BitVec.toNat_sub_of_le (by
      change (BitVec.ofNat 64 tail.length).toNat ≤ 18
      omega),small]
    change 18 - tail.length < 18 ↔ _
    omega
  simp only [test] at pt
  rw [ku 8 (by decide)] at next
  have kept : Keep s t [7,1,8] := by
    intro j free
    have prop : ∀ r : Reg, r ∉ ([7,1,8] : List Reg) →
        r ∉ ([8] : List Reg) ∧ r ∉ ([7,1] : List Reg) := by decide
    obtain ⟨x,y⟩ := prop j free
    rw [kt j x,ku j y]
  have jump : ipPtr t = ipPtr s + 2 := by
    rw [ipPtr,ipPtr,next,kept 15 (by decide)]
    exact indexAdvance _ _ _
  refine ⟨t,pu.join pt,?_,⟨h.bytes.next (pt.mem.trans pu.mem) jump,
    by omega,by omega,by rw [next]; exact pos⟩,kept⟩
  have same : dword t 7 = dword u 7 := by unfold dword; rw [kt 7 (by decide)]
  rw [same,vu,packetWord h.bytes.stored]

theorem ipComplete {bs : Bytes} (p : At s 0x527) (h : IpInput s bs) (tiny : bs.length < 2) :
    ∃ t, CertPath s t 0x527 ∧ dword t 7 = dword s 7 + BitVec.ofNat 32 (total bs) ∧
      Keep s t [7,1,8] := by
  have even := h.even
  have nil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
  exact ⟨s,CertPath.start p,by simp [nil,total],fun _ _ => rfl⟩

theorem ipSum {bs : Bytes} (p : At s 0x50e) (input : Suffix s (ipPtr s) bs)
    (len : bs.length = 20) (index : gpr s 8 = -2) (init : dword s 7 = 0) :
    ∃ t, CertPath s t 0x527 ∧ dword t 7 = BitVec.ofNat 32 (total bs) ∧
      Keep s t [7,1,8] := by
  have inv : IpInput s bs := ⟨input,by omega,by omega,by rw [len,index]; rfl⟩
  obtain ⟨t,pt,sum,keep⟩ := addPairs ipIteration ipComplete p inv (by omega)
  rw [init] at sum
  exact ⟨t,pt,sum.trans (BitVec.zero_add _),keep⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
