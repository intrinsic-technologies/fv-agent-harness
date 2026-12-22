import Kernel.Proofs.BootFrames
import Kernel.Proofs.Words
import Kernel.Spec.Guarantees.Common

noncomputable section

namespace Kernel.Proofs.Direct.Descriptors

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def Area (p : Addr) : Prop := 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1208000

structure Installed (m : Ram) : Prop where
  cs : WordAt m 0x1200008 0x00af9b000000ffff
  ss : WordAt m 0x1200010 0x00cf93000000ffff
  userData : WordAt m 0x1200020 0x00cff3000000ffff
  userCode : WordAt m 0x1200028 0x00affb000000ffff
  trLo : WordAt m 0x1200030 (encodeBusyTssDescLo 0x1202000)
  trHi : WordAt m 0x1200038 0
  gateLo : WordAt m 0x1201020 (encodeIdtGate (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries 2) 8 2).1
  gateHi : WordAt m 0x1201028 (encodeIdtGate (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries 2) 8 2).2
  ist2 : WordAt m 0x120202c 0x1209000
  rsp0 : WordAt m 0x1202004 0x1240000

theorem gate : encodeIdtGate (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries 2) 8 2 = (0x00208e0200087290, 0) := by decide

theorem gateLo_eq : (encodeIdtGate (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries 2) 8 2).1 = 0x00208e0200087290 :=
  congrArg Prod.fst gate

theorem gateHi_eq : (encodeIdtGate (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries 2) 8 2).2 = 0 :=
  congrArg Prod.snd gate

variable {m n : Ram}

theorem Installed.gate (hi : Installed m) :
    WordAt m 0x1201020 0x00208e0200087290 ∧ WordAt m 0x1201028 0 :=
  ⟨gateLo_eq ▸ hi.gateLo, gateHi_eq ▸ hi.gateHi⟩

private def band (lo stop : Nat) (p : Addr) := lo ≤ p.toNat ∧ p.toNat < stop

private theorem apart {lo stop count : Nat} {a : Addr}
    (h : (a.toNat + count ≤ lo ∨ stop ≤ a.toNat) ∧ a.toNat + count ≤ 2^64) :
    Apart (band lo stop) a count := by
  refine ⟨h.2, ?_⟩
  intro p hp
  unfold band at hp
  omega

private theorem keep {lo stop : Nat} {a v : Addr} (hf : Frame (band lo stop) m n)
    (h : WordAt m a v) (inside : lo ≤ a.toNat ∧ a.toNat + 8 ≤ stop ∧ stop ≤ 2^64) :
    WordAt n a v := by
  apply h.frame hf
  intro i hi
  unfold band
  rw [addr_sum _ _ (by omega)]
  omega

private theorem keep_all (hi : Installed m) (hf : Frame (band 0x1200000 0x1202034) m n) :
    Installed n :=
  ⟨keep hf hi.cs (by decide), keep hf hi.ss (by decide),
    keep hf hi.userData (by decide), keep hf hi.userCode (by decide),
    keep hf hi.trLo (by decide), keep hf hi.trHi (by decide),
    keep hf hi.gateLo (by decide), keep hf hi.gateHi (by decide),
    keep hf hi.ist2 (by decide), keep hf hi.rsp0 (by decide)⟩

theorem Installed.frame (hi : Installed m) (hf : Frame Area m n) : Installed n :=
  keep_all hi (hf.mono fun _ hp => ⟨hp.1, Nat.lt_of_lt_of_le hp.2 (by decide)⟩)

theorem Installed.descriptor_frame (hi : Installed m)
    (hf : Frame (DescriptorTables c6iMetalLayout).contains m n) : Installed n :=
  keep_all hi (hf.mono fun _ hp => ⟨hp.1, Nat.lt_of_lt_of_le hp.2 (by decide)⟩)

private def gdtWord (i : Nat) : Addr :=
  [0x0000010000000000#64, 0x00af9b000000ffff, 0x00cf93000000ffff, 0x00cf13000000ffff,
   0x00cff3000000ffff, 0x00affb000000ffff, encodeBusyTssDescLo 0x1202000, 0].getD i 0

private def gdt (m : Ram) :=
  (List.range 8).foldl (fun r i =>
    ramWriteU64 r (0x1200000#64 + BitVec.ofNat 64 (8*i)) (gdtWord i)) m

private theorem gdt_at (m : Ram) (i : Nat) (hi : i < 8) :
    WordAt (gdt m) (0x1200000#64 + BitVec.ofNat 64 (8*i)) (gdtWord i) := by
  have eq : gdt m = storeWords m 0x1200000 8 gdtWord := by rfl
  rw [eq]
  exact stored_word m _ _ _ (by decide) _ hi

private def putGate (r : Ram) (v : Fin 32) :=
  let ist := if v.val == 1 then 1 else if v.val == 2 then 2 else 0
  let words := encodeIdtGate (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v) 8 ist
  let a := 0x1201000#64 + BitVec.ofNat 64 (16 * v.val)
  ramWriteU64 (ramWriteU64 r a words.1) (a + 8) words.2

private def idt (m : Ram) :=
  (List.finRange 32).foldl putGate (ramWriteZeros m 0x1201000 4096)

private def GateAt (m : Ram) :=
  WordAt m 0x1201020 (encodeIdtGate (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries 2) 8 2).1 ∧
  WordAt m 0x1201028 (encodeIdtGate (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries 2) 8 2).2

private theorem put_nmi (m : Ram) : GateAt (putGate m 2) := by
  unfold putGate
  dsimp only
  have hf : Frame (band 0x1201020 0x1201028)
      (ramWriteU64 m 0x1201020 (encodeIdtGate (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries 2) 8 2).1) (putGate m 2) :=
    Frame.u64 _ _ (apart (by decide))
  exact ⟨keep hf (written_word _ _ _) (by decide), written_word _ _ _⟩

private theorem put_other {v : Fin 32} (hv : v ≠ 2) (h : GateAt m) :
    GateAt (putGate m v) := by
  have ne : v.val ≠ 2 := fun he => hv (Fin.ext he)
  have span : Apart (band 0x1201020 0x1201030)
      (0x1201000#64 + BitVec.ofNat 64 (16 * v.val)) 16 := by
    apply apart
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  have hf : Frame (band 0x1201020 0x1201030) m (putGate m v) :=
    (Frame.u64 _ _ (span.first 8 (by decide))).trans
      (Frame.u64 _ _ (span.sub 8 8 (by decide) (by decide)))
  exact ⟨keep hf h.1 (by decide), keep hf h.2 (by decide)⟩

private theorem idt_gate (m : Ram) (xs : List (Fin 32)) (h : 2 ∈ xs ∨ GateAt m) :
    GateAt (xs.foldl putGate m) := by
  induction xs generalizing m with
  | nil => exact h.resolve_left (by simp)
  | cons v xs ih =>
    apply ih
    by_cases hv : v = 2
    · subst v; exact .inr (put_nmi m)
    · rcases h with h | h
      · exact .inl ((List.mem_cons.mp h).resolve_left (Ne.symm hv))
      · exact .inr (put_other hv h)

private theorem idt_frame (m : Ram) : Frame (band 0x1200000 0x1200040) m (idt m) := by
  have span : Apart (band 0x1200000 0x1200040) 0x1201000 4096 := apart (by decide)
  unfold idt
  apply Frame.addList
  · intro v _ r
    have sub := span.sub (16 * v.val) 16 (by decide) (by omega)
    exact (Frame.u64 _ _ (sub.first 8 (by decide))).trans
      (Frame.u64 _ _ (sub.sub 8 8 (by decide) (by decide)))
  exact Frame.zeros _ span

private def tss (r : Ram) :=
  let r := ramWriteZeros r 0x1202000 104
  let r := ramWriteU64 r 0x1202004 0x1240000
  let r := ramWriteU64 r 0x1202024 0x1220000
  ramWriteU64 r 0x120202c 0x1209000

private theorem tss_frame (r : Ram) : Frame (band 0x1200000 0x1202000) r (tss r) := by
  unfold tss
  apply Frame.add64 (apart (by decide))
  apply Frame.add64 (apart (by decide))
  apply Frame.add64 (apart (by decide))
  exact Frame.zeros _ (apart (by decide))

private theorem rsp (r : Ram) : WordAt (tss r) 0x1202004 0x1240000 := by
  let first := ramWriteU64 (ramWriteZeros r 0x1202000 104) 0x1202004 0x1240000
  have hf : Frame (band 0x1202004 0x120200c) first (tss r) := by
    unfold tss
    apply Frame.add64 (apart (by decide))
    exact Frame.u64 _ _ (apart (by decide))
  exact keep hf (written_word _ _ _) (by decide)

private theorem descriptor_words (m : Ram) : Installed (tss (idt (gdt m))) := by
  have hf := tss_frame (idt (gdt m))
  have hg := (idt_frame (gdt m)).trans
    (hf.mono fun _ hp => ⟨hp.1, Nat.lt_of_lt_of_le hp.2 (by decide)⟩)
  have d := idt_gate (ramWriteZeros (gdt m) 0x1201000 4096) (List.finRange 32) (.inl (by decide))
  exact ⟨keep hg (gdt_at m 1 (by decide)) (by decide), keep hg (gdt_at m 2 (by decide)) (by decide),
    keep hg (gdt_at m 4 (by decide)) (by decide), keep hg (gdt_at m 5 (by decide)) (by decide),
    keep hg (gdt_at m 6 (by decide)) (by decide), keep hg (gdt_at m 7 (by decide)) (by decide),
    keep hf d.1 (by decide), keep hf d.2 (by decide), written_word _ _ _, rsp _⟩

def tables (m : Ram) :=
  let r := ramWriteU16 (tss (idt (gdt m))) 0x1202066 0x0068
  Nat.fold 8193 (fun i _ acc =>
    PhysicalMemory.write acc (0x1202068#64 + BitVec.ofNat 64 i) 0xff) r

theorem tables_installed (m : Ram) : Installed (tables m) := by
  apply keep_all (descriptor_words m)
  unfold tables
  apply Frame.addFold
  · intro i hi r
    have region : Apart (band 0x1200000 0x1202034) 0x1202068 8193 := apart (by decide)
    exact Frame.write _ _ _ ((region.sub i 1 (by decide) hi).not_mem (by decide))
  exact Frame.u16 _ _ (apart (by decide))

end Kernel.Proofs.Direct.Descriptors
