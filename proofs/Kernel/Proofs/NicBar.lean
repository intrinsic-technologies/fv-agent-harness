import Kernel.Proofs.ServiceTailRearm
import X86Proofs.Step.Memory

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Service Service.Shadow
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def store (m : Ram) (off : Nat) (v : BitVec 32) : Ram :=
  memStore m (BitVec.ofNat 64 (0xa8000000 + off)) v

variable {cfg : Ena.Config} {m n : Ram} {off k len : Nat} {v : BitVec 32}

theorem stored (cfg : Ena.Config) (m : Ram) (off : Nat) (v : BitVec 32) :
    Contains cfg (store m off v) off (octets v.toNat) := by
  intro i hi
  rw [atByte,bar_base,BitVec.ofNat_add]
  exact memStore_getElem?_self m (BitVec.ofNat 64 (0xa8000000 + off)) v (by decide) i hi

theorem store_reg (cfg : Ena.Config) (m : Ram) (off : Nat) (v : BitVec 32) :
    regWord cfg (store m off v) off 4 = v.toNat := by
  rw [(stored cfg m off v).decoded, value_octets _ v.isLt]

theorem store_away (cfg : Ena.Config) (m : Ram) (v : BitVec 32)
    (ho : off + 4 ≤ barSize) (hk : k + len ≤ barSize)
    (sep : off + 4 ≤ k ∨ k + len ≤ off) (i : Nat) (hi : i < len) :
    peek (store m off v) (atByte cfg k i) = peek m (atByte cfg k i) := by
  have hb := bar_bound cfg
  unfold store atByte
  rw [← show cfg.mmioBase.toNat = 0xa8000000 by rw [bar_base]; rfl]
  apply memStore_getElem?_of_ne
  intro j hj eq
  rw [← BitVec.ofNat_add] at eq
  have h := congrArg BitVec.toNat eq
  rw [addr_nat (by omega), addr_nat (by omega)] at h
  omega

theorem store_other (cfg : Ena.Config) (m : Ram) (v : BitVec 32)
    (ho : off + 4 ≤ barSize) (hk : k + len ≤ barSize)
    (sep : off + 4 ≤ k ∨ k + len ≤ off) :
    regWord cfg (store m off v) k len = regWord cfg m k len := by
  have same : readBytes (store m off v) (cfg.mmioBase.toNat + k) len =
      readBytes m (cfg.mmioBase.toNat + k) len :=
    read_agree (store_away cfg m v ho hk sep)
  rw [regWord,regWord,same]

theorem capture_store (cfg : Ena.Config) (m : Ram) (off : Nat) (v : BitVec 32) :
    capture cfg (store m off v) off =
      if v.toNat.toUInt32 = sentinel then none else some ⟨off,v.toNat.toUInt32⟩ := by
  let f := octets v.toNat
  have byte (i : Nat) (hi : i < 4) :
      (store m off v)[BitVec.ofNat 64 (cfg.mmioBase.toNat + off + i)]? = some (f i) :=
    stored cfg m off v i hi
  let word : ByteArray := ⟨#[f 0,f 1,f 2,f 3]⟩
  have rd : readBytes (store m off v) (cfg.mmioBase.toNat + off) 4 = some word := by
    simp only [readBytes,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
      Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,bind_pure]
    rw [show List.range' 0 4 1 = [0,1,2,3] from rfl]
    simp only [List.forIn_cons,List.forIn_nil,byte 0 (by decide),byte 1 (by decide),
      byte 2 (by decide),byte 3 (by decide)]
    rfl
  have val : field word 0 4 = v.toNat := value_octets _ v.isLt
  rw [capture,rd]
  change (do
    guard ((field word 0 4).toUInt32 != sentinel)
    pure ⟨off,(field word 0 4).toUInt32⟩) = (if _ then _ else _ : Option MmioWriteEvent)
  rw [val]
  generalize v.toNat.toUInt32 = u
  split <;> rename_i h <;> simp [h,guard]

theorem events_store (empty : barEvents cfg m = []) (hit : off ∈ triggers) (v : BitVec 32) :
    barEvents cfg (store m off v) =
      if v.toNat.toUInt32 = sentinel then [] else [⟨off,v.toNat.toUInt32⟩] := by
  let event := if v.toNat.toUInt32 = sentinel then none else some (Kernel.Spec.Ena.MmioWriteEvent.mk off v.toNat.toUInt32)
  have cap (k : Nat) (hk : k ∈ triggers) :
      capture cfg (store m off v) k = if k = off then event else none := by
    by_cases h : k = off
    · subst k
      rw [ite_eq_left rfl]
      exact capture_store _ _ _ _
    · have sep : ∀ a ∈ triggers, ∀ b ∈ triggers, b ≠ a → a + 4 ≤ b ∨ b + 4 ≤ a := by decide
      have same : Same cfg m (store m off v) k :=
        store_away cfg m v (trigger_bound hit).1 (trigger_bound hk).1 (sep off hit k hk h)
      rw [ite_eq_right h,same.cap,no_events_iff.mp empty k hk]
  have scan (xs : List Nat) (sub : ∀ x ∈ xs, x ∈ triggers) :
      xs.filterMap (capture cfg (store m off v)) =
        xs.filterMap (fun k => if k = off then event else none) := by
    induction xs with
    | nil => rfl
    | cons k xs ih =>
      rw [List.filterMap_cons,List.filterMap_cons,cap k (sub _ (.head _)),
        ih (fun x hx => sub _ (.tail _ hx))]
  rw [barEvents,scan triggers (fun _ h => h)]
  simp only [triggers,List.mem_cons,List.not_mem_nil,or_false] at hit
  unfold event
  split <;> rcases hit with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem events_config (empty : barEvents cfg m = []) (ho : off + 4 ≤ barSize)
    (sep : ∀ k ∈ triggers, off + 4 ≤ k ∨ k + 4 ≤ off) (v : BitVec 32) :
    barEvents cfg (store m off v) = [] := by
  apply no_events_iff.mpr
  intro k hk
  have same : Same cfg m (store m off v) k :=
    store_away cfg m v ho (trigger_bound hk).1 (sep k hk)
  rw [same.cap,no_events_iff.mp empty k hk]

end Kernel.Proofs.Direct.NicBar
