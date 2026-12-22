import Kernel.Proofs.InterruptControl
import Kernel.Proofs.BusMemoryHighLogical

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def Canonical (cr4 : Addr) (ip : Addr) : Prop :=
  Is_Canonical_Wrt_Position ip (if cr4.extractLsb' 12 1 == 1 then 57 else 48) = .ok true

theorem canonical48 (ip : Addr) :
    Is_Canonical_Wrt_Position ip 48 = .ok true ↔
      ip.toNat < 2^47 ∨ 2^64 - 2^47 ≤ ip.toNat := by
  change (if ip.extractLsb' 47 1 == (0 : BitVec 1)
    then Except.ok (ε := Runtime.Error Empty) (ip.extractLsb' 48 16 == (0 : BitVec 16))
    else Except.ok (ip.extractLsb' 48 16 == BitVec.allOnes 16)) = Except.ok true ↔ _
  have hi := ip.isLt
  split <;> simp only [Except.ok.injEq,beq_iff_eq] at *
  all_goals
    simp only [← BitVec.toNat_inj,BitVec.extractLsb',Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat,BitVec.reduceToNat,show (BitVec.allOnes 16).toNat = 65535 by decide] at *
    omega

theorem canonical57 (ip : Addr) :
    Is_Canonical_Wrt_Position ip 57 = .ok true ↔
      ip.toNat < 2^56 ∨ 2^64 - 2^56 ≤ ip.toNat := by
  change (if ip.extractLsb' 56 1 == (0 : BitVec 1)
    then Except.ok (ε := Runtime.Error Empty) (ip.extractLsb' 57 7 == (0 : BitVec 7))
    else Except.ok (ip.extractLsb' 57 7 == BitVec.allOnes 7)) = Except.ok true ↔ _
  have hi := ip.isLt
  split <;> simp only [Except.ok.injEq,beq_iff_eq] at *
  all_goals
    simp only [← BitVec.toNat_inj,BitVec.extractLsb',Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat,BitVec.reduceToNat,show (BitVec.allOnes 7).toNat = 127 by decide] at *
    omega

theorem canonical_of_48 {ip : Addr} (cr4 : Addr)
    (h : Is_Canonical_Wrt_Position ip 48 = .ok true) : Canonical cr4 ip := by
  unfold Canonical
  split
  · rw [canonical57]
    rw [canonical48] at h
    omega
  · exact h

theorem canonical_text {ip : Addr} (cr4 : Addr) (h : inText ip) : Canonical cr4 ip :=
  canonical_of_48 cr4 (isCanonicalWrtPosition48_run_of_low32 ip (by unfold inText at h; omega))

variable [inst : Bindings] {s : BusCpu} {ip : Addr}

theorem target (cs : Segment) (h : Canonical s.CR4 ip) :
    (Emulate_Iret_Target_Check cs ip true).run s = (.ok (),s) := by
  have la : X86.CR4.LA57.run s = (.ok (s.CR4.extractLsb' 12 1),s) := rfl
  unfold Emulate_Iret_Target_Check
  spec_bind_with la
  unfold Canonical at h
  spec_bind_with (liftM_run_of_ok h s)
  rfl

theorem pinned (m : Walk.Machine inst s) :
    Canonical s.CR4 ip ↔ ip.toNat < 2^47 ∨ 2^64 - 2^47 ≤ ip.toNat := by
  rw [m.cr4]
  exact canonical48 ip

theorem check (m : Walk.Machine inst s) {cs : Segment} (flat : FlatCode64 cs)
    (h : Canonical s.CR4 ip) : (Check_New_RIP cs ip).run s = (.ok (),s) := by
  have pos := (canonical48 ip).mpr ((pinned m).mp h)
  have can := (isCanonicalWrtPagingMode_zero_run s ip true).trans
    (m.canonical ip 1 (by decide) pos (by rw [BitVec.add_sub_cancel]; exact pos) true)
  unfold Check_New_RIP
  spec_bind_with (flat.1 s m.lma)
  spec_bind_with can
  rfl

end Kernel.Proofs.Direct.RunNmi
