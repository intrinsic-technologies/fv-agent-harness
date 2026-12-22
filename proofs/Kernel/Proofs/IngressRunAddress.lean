import Kernel.Proofs.IngressRunHeader
import Kernel.Proofs.BusMemoryWords

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m : Ram} {a b : Addr} {bits id off i j : Nat} {f : ByteArray}
  {mac : MacAddr} {cfg : FilterConfig}

theorem or_zero (a b : Word) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by bv_kernel

theorem xor_zero (a b : Word) : a ^^^ b = 0 ↔ a = b := by bv_kernel

theorem delta_zero (size : bits ≤ 32) (div : bits % 8 = 0)
    (ha : ∀ k < bits/8, (peek m (a + bump k)).isSome)
    (hb : ∀ k < bits/8, (peek m (b + bump k)).isSome) :
    delta m a b bits = 0 ↔ ∀ k < bits/8, peek m (a + bump k) = peek m (b + bump k) := by
  have back (v : BitVec bits) : (low32 (v.setWidth 64)).setWidth bits = v := by
    rw [low32,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      BitVec.setWidth_setWidth_of_le _ size,BitVec.setWidth_eq]
  have left := BusMemory.of_present m a bits ha
  have right := BusMemory.of_present m b bits hb
  rw [delta,xor_zero]
  constructor
  · intro eq k hk
    have val := congrArg (BitVec.setWidth bits) eq
    rw [back,back] at val
    exact (left k hk).trans ((congrArg (fun v => some (storedByte v k)) val).trans (right k hk).symm)
  · intro eq
    have same : BusMemory.ValueAt m a (memLoad m b bits) :=
      fun k hk => (eq k hk).trans (right k hk)
    rw [same.ram div]

def MacAt (m : Ram) (j : Nat) (mac : MacAddr) : Prop :=
  ∀ k < 6, peek m (cfgPtr + bump (j+k)) = some (PacketFilter.byteAt mac.toBytes k)

structure Installed (m : Ram) (cfg : FilterConfig) : Prop where
  peer : MacAt m 0 cfg.nextHopMac
  self : MacAt m 6 cfg.nicMac
  host : cfgField m 12 32 = cfg.localIpBe.toBitVec
  provider : cfgField m 16 32 = cfg.providerIpBe.toBitVec
  port : cfgField m 20 16 = cfg.providerPort.toUInt32.toBitVec

theorem mac_bytes :
    (∀ k < 6, PacketFilter.byteAt f (i+k) = PacketFilter.byteAt mac.toBytes k) ↔
      macMatchesAt f i mac = true := by
  simp only [macMatchesAt,Bool.and_eq_true,beq_iff_eq]
  constructor
  · intro h
    exact ⟨⟨⟨⟨⟨h 0 (by decide),h 1 (by decide)⟩,h 2 (by decide)⟩,
      h 3 (by decide)⟩,h 4 (by decide)⟩,h 5 (by decide)⟩
  · rintro ⟨⟨⟨⟨⟨b0,b1⟩,b2⟩,b3⟩,b4⟩,b5⟩ k hk
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl
    · exact b0
    · exact b1
    · exact b2
    · exact b3
    · exact b4
    · exact b5

theorem mac_chunk (h : RunService.Payload m id off f) (ptrOk : MacAt m j mac)
    (fit : i+6 ≤ f.size) (start bits : Nat) (size : bits ≤ 32)
    (div : bits % 8 = 0) (fits : start + bits/8 ≤ 6) :
    delta m (ptr id off + bump (i+start)) (cfgPtr + bump (j+start)) bits = 0 ↔
      ∀ k < bits/8, PacketFilter.byteAt f (i+(start+k)) = PacketFilter.byteAt mac.toBytes (start+k) := by
  have left (k : Nat) (hk : k < bits/8) :
      peek m (ptr id off + bump (i+start) + bump k) =
        some (PacketFilter.byteAt f (i+(start+k))) := by
    rw [BitVec.add_assoc,bump_add,Nat.add_assoc]
    exact payload_byte h (by omega)
  have right (k : Nat) (hk : k < bits/8) :
      peek m (cfgPtr + bump (j+start) + bump k) =
        some (PacketFilter.byteAt mac.toBytes (start+k)) := by
    rw [BitVec.add_assoc,bump_add,Nat.add_assoc]
    exact ptrOk _ (by omega)
  rw [delta_zero size div (fun k hk => by rw [left k hk]; rfl)
    (fun k hk => by rw [right k hk]; rfl)]
  exact forall_congr' fun k => forall_congr' fun hk => by rw [left k hk,right k hk,Option.some.injEq]

theorem mac_match (h : RunService.Payload m id off f) (ptrOk : MacAt m j mac)
    (fit : i+6 ≤ f.size) :
    (delta m (ptr id off + bump i) (cfgPtr + bump j) 32 = 0 ∧
      delta m (ptr id off + bump (i+4)) (cfgPtr + bump (j+4)) 16 = 0) ↔
      macMatchesAt f i mac = true := by
  have lo := mac_chunk h ptrOk fit 0 32 (by decide) rfl (by decide)
  have hi := mac_chunk h ptrOk fit 4 16 (by decide) rfl (by decide)
  rw [← mac_bytes]
  constructor
  · rintro ⟨a,b⟩ k hk
    by_cases low : k < 4
    · simpa only [Nat.zero_add] using lo.mp a k low
    · have eq : 4 + (k-4) = k := by omega
      simpa only [eq] using hi.mp b (k-4) (by omega)
  · intro eq
    exact ⟨lo.mpr (fun k hk => eq _ (by omega)),hi.mpr (fun k hk => eq _ (by omega))⟩

theorem mac_ok (h : RunService.Payload m id off f) (ins : Installed m cfg) (lo : 54 ≤ f.size) :
    macDiff m (ptr id off) = 0 ↔ (macMatchesAt f 0 cfg.nicMac && macMatchesAt f 6 cfg.nextHopMac) = true := by
  rw [Bool.and_eq_true,← mac_match h ins.self (by omega : 0+6 ≤ f.size),
    ← mac_match h ins.peer (by omega : 6+6 ≤ f.size)]
  simp only [macDiff,or_zero,true_and,and_assoc]

end Kernel.Proofs.Direct.IngressFilter
