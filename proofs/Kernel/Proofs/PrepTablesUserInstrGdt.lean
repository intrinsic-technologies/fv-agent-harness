import Kernel.Proofs.PrepTablesModel
import Kernel.Proofs.UserStateDescriptor
import Kernel.Proofs.UserInstrPrefix

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open DescriptorRead
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {m r : Ram}

theorem placeholder_boot [NetworkConfig] (hb : Booted pin w e b) :
    WordAt b.cpu.external 0x1200018 0x00cf13000000ffff := by
  obtain ⟨d,_,_,hr⟩ := (entry hb).memory
  rw [hr]
  have installed := Table.install_holds (t := PrepTables.gdtTable) (loaded d.ram) (by decide)
  have table := installed.frame (by decide) ((PrepTables.model_gdt (w := w) hb.1 e d.ram).mono
    fun _ hp => ⟨hp.1,Nat.lt_of_lt_of_le hp.2 (by decide)⟩)
  exact table 3 (by decide)

theorem placeholder_frame (h : WordAt m 0x1200018 0x00cf13000000ffff)
    (hf : Frame (DescriptorTables c6iMetalLayout).contains m r) :
    WordAt r 0x1200018 0x00cf13000000ffff := by
  apply h.frame hf
  intro j hj
  change 0x1200000 ≤ (0x1200018#64 + BitVec.ofNat 64 j).toNat ∧
    (0x1200018#64 + BitVec.ofNat 64 j).toNat < 0x1204069
  rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  simp only [BitVec.reduceToNat]
  omega

variable {i : Fin 16} {s z : BusCpu}

theorem placeholder_variant (h : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (v : Prefix.Variant i s z) : WordAt z.external.ram 0x1200018 0x00cf13000000ffff := by
  obtain ⟨_,_,_,ha,rfl⟩ := v
  exact placeholder_frame h (fun p hp => ha p (.inr (.inr hp)))

namespace Selector

theorem offset (sel : Segment_Selector) :
    descriptorOffset sel = 8 * (Segment_Selector.Index sel).toNat := by
  have bound : (Segment_Selector.Index sel).toNat < 8192 := (Segment_Selector.Index sel).isLt
  change (BitVec.ofNat 16 (((Segment_Selector.Index sel).toNat <<< 3) + 0)).toNat = _
  rw [BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  exact Nat.mul_comm _ _

theorem isNull (sel : Segment_Selector) :
    Is_Null_Segment_Selector sel =
      .ok ((Segment_Selector.Index sel == 0) && (Segment_Selector.TI sel == 0)) := rfl

theorem isLocal (sel : Segment_Selector) :
    Is_Local_Segment_Selector sel = .ok (Segment_Selector.TI sel == 1) := rfl

theorem index_pos {sel : Segment_Selector}
    (nonnull : Is_Null_Segment_Selector sel = .ok false)
    (global : Is_Local_Segment_Selector sel = .ok false) :
    0 < (Segment_Selector.Index sel).toNat := by
  have ti : Segment_Selector.TI sel = 0 := by
    rw [isLocal,Except.ok.injEq,beq_eq_false_iff_ne] at global
    have : ∀ x : BitVec 1, x ≠ 1 → x = 0 := by decide
    exact this _ global
  apply Nat.pos_of_ne_zero
  intro h
  have hz : Segment_Selector.Index sel = 0 := BitVec.eq_of_toNat_eq h
  rw [isNull,hz,ti] at nonnull
  exact Bool.false_ne_true (Except.ok.inj nonnull).symm

def value (sel : Segment_Selector) : Addr :=
  PrepTables.gdtTable.word (Segment_Selector.Index sel).toNat

theorem word (h : Descriptors.Installed m)
    (gap : WordAt m 0x1200018 0x00cf13000000ffff) (sel : Segment_Selector)
    (nonnull : Is_Null_Segment_Selector sel = .ok false)
    (global : Is_Local_Segment_Selector sel = .ok false)
    (within : descriptorOffset sel + 8 ≤ 64) :
    WordAt m (gdtAddress sel) (value sel) := by
  have pos := index_pos nonnull global
  rw [offset] at within
  unfold gdtAddress value
  rw [offset]
  let k := (Segment_Selector.Index sel).toNat
  have cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  change WordAt m (0x1200000#64 + BitVec.ofNat 64 (8*k)) (PrepTables.gdtTable.word k)
  rcases cases with hi|hi|hi|hi|hi|hi|hi <;> rw [hi]
  · exact h.cs
  · exact h.ss
  · exact gap
  · exact h.userData
  · exact h.userCode
  · exact h.trLo
  · exact h.trHi

variable [inst : Bindings]

theorem load (hw : UserState.Hardware inst i s)
    (gap : WordAt s.external.ram 0x1200018 0x00cf13000000ffff)
    (sel : Segment_Selector) (seg : Segment)
    (nonnull : Is_Null_Segment_Selector sel = .ok false)
    (global : Is_Local_Segment_Selector sel = .ok false)
    (within : descriptorOffset sel + 8 ≤ 64) :
    (Load_Segment_Descriptor sel seg false).run s =
      (.ok (DescriptorRead.loaded seg sel (value sel)),DescriptorRead.afterLinear s) :=
  hw.load sel seg nonnull global within (word hw.tables.installed gap sel nonnull global within)

end Selector
end Kernel.Proofs.Direct.UserInstr
