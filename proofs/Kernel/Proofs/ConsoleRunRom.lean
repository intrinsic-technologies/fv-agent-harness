import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.FsRecoveryForms

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20a209 : Site 0x20a209 (Form.load32 0 (.rip 0x21bd)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a2c9 : Site 0x20a2c9 (Form.load32 0 (.rip 0x2101)) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a312 : Site 0x20a312 (FsRecovery.Form16.read16 0 (.rip 0x20bb)) :=
  ⟨FsRecovery.Form16.read16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Form16.read16_local _ _,by decide +kernel,by intro s t; rfl⟩

variable [Kernel.Proofs.NetworkConfig]

structure FileValue {n : Nat} (p : Addr) (v : BitVec n) : Prop where
  lo : 0x20c000 ≤ p.toNat
  hi : p.toNat + n/8 ≤ 0x20c578
  data : ∀ i : Fin (n/8), ofFile (p.toNat-0x1ff000+i.val) = storedByte v i.val

variable {p : Addr} {n : Nat} {v : BitVec n} {m : Ram}

theorem FileValue.bytes (h : FileValue p v) (code : Immutable m) : BusMemory.ValueAt m p v := by
  obtain ⟨lo,hi,data⟩ := h
  intro i lt
  have eq := peek_window (r := m) (a := p.toNat) (n := n/8) (by omega) (by omega)
    (fun q l u => code q (.inr (by unfold inRO; omega))) i lt
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  exact eq.trans (congrArg some (data ⟨i,lt⟩))

theorem localAddress : FileValue 0x20c3cc Kernel.Proofs.selectedDestination.localIp.toBitVec :=
  ⟨by decide,by decide,by
    rintro ⟨j,lt⟩
    change j < 4 at lt
    simp only
    rw [show (0x20c3cc : Addr).toNat - 0x1ff000 + j = filterOffset + (12+j) by rw [← Nat.add_assoc]; rfl]
    rw [ofFile, ite_eq_left (by unfold configurable; omega), Nat.add_sub_cancel_left]
    generalize Kernel.Proofs.selectedDestination = d
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with
      rfl|rfl|rfl|rfl <;> rfl⟩

theorem peerAddress : FileValue 0x20c3d0 Kernel.Proofs.selectedDestination.peerIp.toBitVec :=
  ⟨by decide,by decide,by
    rintro ⟨j,lt⟩
    change j < 4 at lt
    simp only
    rw [show (0x20c3d0 : Addr).toNat - 0x1ff000 + j = filterOffset + (16+j) by rw [← Nat.add_assoc]; rfl]
    rw [ofFile, ite_eq_left (by unfold configurable; omega), Nat.add_sub_cancel_left]
    generalize Kernel.Proofs.selectedDestination = d
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with
      rfl|rfl|rfl|rfl <;> rfl⟩

theorem peerPort : FileValue 0x20c3d4 Kernel.Proofs.selectedDestination.peerPort.toBitVec :=
  ⟨by decide,by decide,by
    rintro ⟨j,lt⟩
    change j < 2 at lt
    simp only
    rw [show (0x20c3d4 : Addr).toNat - 0x1ff000 + j = filterOffset + (20+j) by rw [← Nat.add_assoc]; rfl]
    rw [ofFile, ite_eq_left (by unfold configurable; omega), Nat.add_sub_cancel_left]
    generalize Kernel.Proofs.selectedDestination = d
    rcases (show j=0 ∨ j=1 by omega) with
      rfl|rfl <;> rfl⟩

end Kernel.Proofs.Direct.Console.Report
