import Harness.Proofs.ServiceObservableLibEffects

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure.Library
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
local notation "Fr" => Launch.Machine.Frame

variable {s t : Slot.CPU} {len : Nat} {ra : Word}

def Object (s : Slot.CPU) (len : Nat) : Prop :=
  0x100160130 ≤ (gpr s 7).toNat ∧ (gpr s 7).toNat + len ≤ 0x100160678

theorem Object.range (h : Object s len) (live : Slot.Backed s.external.ram) :
    WritableRange s (gpr s 7) len := by
  obtain ⟨lo,hi⟩ := h
  refine ⟨Nat.le_trans (by decide) lo,by omega,?_⟩
  intro j lt
  have eq : (bump (gpr s 7) j).toNat = (gpr s 7).toNat + j := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  exact (live.perms (.inl (by omega))).2

structure Filled (s t : Slot.CPU) (len : Nat) : Prop where
  result : WriteEffect s t (List.replicate len 0)
  same : SameTransport s t
  delta : Secure.Delta s t (stackPtr s).toNat
  flags : Secure.SameFlags s t

theorem fill (p : Fr s 0x82 1 [ra]) (room : Secure.globalEnd + 8 ≤ (stackPtr s).toNat)
    (obj : Object s len) (wr : WritableRange s (gpr s 7) len)
    (count : gpr s 2 = BitVec.ofNat 64 len) (zero : gpr s 6 = 0)
    (limit : ra.toNat < memoryLimit Slot.Mem) (safe : SafeReturn ra) :
    ∃ t, Filled s t len := by
  let zeros : JobChannel.Bytes := List.replicate len 0
  have size : zeros.length = len := List.length_replicate
  obtain ⟨lo,hi⟩ := obj
  have stack : 0x103ef1000 + 8 ≤ (stackPtr s).toNat := room
  have dst : WriteRange s zeros :=
    ⟨size.symm ▸ wr,Nat.le_trans (by decide) lo,.inl (by omega)⟩
  have exactLen : (gpr s 2).toNat = zeros.length := by
    rw [count,size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have sameByte : ∀ b ∈ zeros, b.toBitVec = octet s 6 := by
    intro b mem
    have eq : b = 0 := (List.mem_replicate.mp mem).2
    rw [eq,octet,zero]
    rfl
  obtain ⟨t,w⟩ := memsetSafe p limit safe dst exactLen sameByte
  obtain ⟨d,f⟩ := w.service room (Nat.le_refl _) (.inl ⟨by omega,by omega⟩) (by omega)
  exact ⟨t,w,w.same (Nat.le_trans (by decide) room) (Nat.le_trans (by decide) lo),d,f⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Init
