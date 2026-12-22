import Kernel.Proofs.PrepMemoryRecords
import Kernel.Proofs.ByteFrame
import Kernel.Proofs.PageBackingData

namespace Kernel.Proofs.Direct.PrepRam
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {l : Loader} {w : InitialWorld} {e : PlatformEnv} {m r : Ram}

structure Tags (l : Loader) (m : Ram) : Prop where
  magic : BusMemory.ValueAt m 0x20d208 (0x2badb002#32)
  info : BusMemory.ValueAt m 0x20d20c l.info.toNat.toUInt32.toBitVec

theorem Tags.frame (h : Tags l m) (keep : Frame (Window 0x20d208 8) m r) : Tags l r := by
  refine ⟨h.magic.frame keep ?_,h.info.frame keep ?_⟩
  all_goals
    intro i hi
    unfold Window
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega

theorem Tags.readInfo (h : Tags l m) (input : l.Valid w e r) :
    (memLoad m 0x20d20c 32).setWidth 64 = l.info := by
  have bound : l.info.toNat + 52 ≤ 0x40000000 :=
    LoaderSpan.safe_bound (LoaderSpan.info_ok input).1
  rw [h.info.ram (by decide),addr_eq,BitVec.toNat_setWidth]
  change l.info.toNat % 2^32 % 2^64 = l.info.toNat
  omega

private theorem written_tags (l : Loader) (m : Ram) :
    Tags l (ramWriteU32 (ramWriteU32 m 0x20d208 0x2badb002) 0x20d20c l.info.toNat.toUInt32) := by
  have magic : BusMemory.ValueAt (ramWriteU32 m 0x20d208 0x2badb002) 0x20d208
      (0x2badb002#32) := by
    rw [← PrepMemory.store32_eq]
    exact memStore_getElem?_self_of_le _ _ _ (by decide)
  constructor
  · have keep := Frame.u32 (P := fun p => p.toNat < 0x20d20c)
      (ramWriteU32 m 0x20d208 0x2badb002) (a := 0x20d20c) l.info.toNat.toUInt32
      ⟨by decide,fun _ hp => .inl hp⟩
    apply magic.frame keep
    intro i hi
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  · rw [← PrepMemory.store32_eq]
    exact memStore_getElem?_self_of_le _ _ _ (by decide)

private theorem tag_skip {a : Addr} {n : Nat} (lo : 0x1200000 ≤ a.toNat)
    (hi : a.toNat+n ≤ 2^64) : Apart (Window 0x20d208 8) a n :=
  ⟨hi,fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by omega))⟩

variable [Kernel.Proofs.NetworkConfig]

private theorem early_tags (m : Ram) : Frame (Window 0x20d208 8) m (earlyIdt pin m) := by
  unfold earlyIdt
  dsimp only
  apply Frame.add32 (tag_skip (by decide) (by decide))
  apply Frame.add16 (tag_skip (by decide) (by decide))
  apply Frame.add64 (tag_skip (by decide) (by decide))
  apply Frame.add64 (tag_skip (by decide) (by decide))
  exact Frame.zeros _ (tag_skip (by decide) (by decide))

theorem long_tags {s : RamState} (entry : LongEntry pin l e s) : Tags l s.external := by
  obtain ⟨_,out,_,_,_,_,he⟩ := entry
  rw [congrArg (fun x : RamState => x.external) he]
  apply (written_tags l out).frame
  refine Frame.trans ?_ (early_tags _)
  have apart : ∀ p, Window 0x20d208 8 p → OutPT p :=
    fun _ h => .inl (Nat.lt_of_lt_of_le h.2 (by decide))
  refine Frame.trans ?_ ((paging_frame _).mono apart)
  apply Frame.addRange (tag_skip (by decide) (by decide))
  apply Frame.bytes
  rw [LoaderSpan.read_size]
  exact tag_skip (by decide) (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem Tags.canonical (h : Tags l m) :
    memStore m 0x20d20c (0x800000#32) = PrepMemory.tags m := by
  have fixed : memStore m 0x20d208 (0x2badb002#32) = m := by
    apply Std.ExtHashMap.ext_getElem?
    intro p
    by_cases hit : ∃ i : Nat, i < 4 ∧ 0x20d208#64 + BitVec.ofNat 64 i = p
    · obtain ⟨i,hi,rfl⟩ := hit
      exact (memStore_getElem?_self_of_le _ _ _ (by decide) i hi).trans (h.magic i hi).symm
    · exact memStore_getElem?_of_ne _ _ _ _ fun i hi eq => hit ⟨i,hi,eq⟩
  unfold PrepMemory.tags
  rw [← PrepMemory.store32_eq,← PrepMemory.store32_eq]
  change _ = memStore (memStore m 0x20d208 (0x2badb002#32)) 0x20d20c (0x800000#32)
  rw [fixed]

theorem Tags.model (h : Tags l m) {b : PlatformState} (boot : Booted pin w e b) :
    Frame (Window 0x20d208 8) (memStore m 0x20d20c (0x800000#32)) b.cpu.external := by
  rw [h.canonical]
  have actual : WordAt (PrepMemory.tags m) 0x20d208 0x008000002badb002 :=
    written_word m 0x20d208 0x008000002badb002
  intro p hp
  obtain ⟨i,hi,rfl⟩ := LoaderSpan.offset (a := 0x20d208) (n := 8) (p := p) hp
  exact (PageBacking.multiboot boot i hi).trans (actual i hi).symm

end Kernel.Proofs.Direct.PrepRam
