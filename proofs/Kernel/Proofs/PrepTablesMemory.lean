import Kernel.Proofs.PrepNmiEntry
import Kernel.Proofs.BusMemoryWords
import Kernel.Proofs.LoaderSpanRelocate
import Kernel.Spec.GrubBoot.Preparation

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepTables

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World
open BusMemory
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {m n : Ram}

private theorem ro_operand (h : Immutable m) (a : Nat) {k : Nat} (v : BitVec k)
    (lo : 0x20c000 ≤ a) (hi : a + k / 8 ≤ 0x20c3c0)
    (bytes : ∀ i : Fin (k / 8), pinnedByte (a - 0x1ff000 + i.val) = storedByte v i.val) :
    ValueAt m (BitVec.ofNat 64 a) v := by
  intro i lt
  rw [peek_window (r := m) (a := a) (n := k / 8) (by omega) (by omega)
    (fun p hlo hhi => h p (.inr (by unfold inRO; omega))) i lt,
    ofFile_fixed (a - 0x1ff000 + i) (by unfold configurable filterOffset; omega),bytes ⟨i,lt⟩]

theorem gdtr_values (h : Immutable m) :
    ValueAt m 0x20c288 (63#16) ∧ ValueAt m 0x20c28a (0x1200000#64) :=
  ⟨ro_operand h 0x20c288 _ (by decide) (by decide) (by decide +kernel),
   ro_operand h 0x20c28a _ (by decide) (by decide) (by decide +kernel)⟩

theorem idtr_values (h : Immutable m) :
    ValueAt m 0x20c298 (511#16) ∧ ValueAt m 0x20c29a (0x1201000#64) :=
  ⟨ro_operand h 0x20c298 _ (by decide) (by decide) (by decide +kernel),
   ro_operand h 0x20c29a _ (by decide) (by decide) (by decide +kernel)⟩

def TaskArea (p : Addr) := 0x1200030 ≤ p.toNat ∧ p.toNat < 0x1200040

def freeWord : Addr := 0x0100892020002068

structure Available (m : Ram) : Prop where
  low : WordAt m 0x1200030 freeWord
  high : WordAt m 0x1200038 0

omit [Kernel.Proofs.NetworkConfig] in
theorem Available.frame (h : Available m) (f : Frame TaskArea m n) : Available n := by
  refine ⟨h.low.frame f ?_,h.high.frame f ?_⟩
  all_goals
    intro i hi
    unfold TaskArea
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega

private theorem available_copy (h : Immutable m) :
    Available (ramWriteBytes m 0x1200000 (ramReadBytes m 0x20c240 64)) := by
  let bytes := ramReadBytes m 0x20c240 64
  have len : bytes.size = 64 := LoaderSpan.read_size _ _ _
  have dst := LoaderSpan.written m 0x1200000 bytes (by rw [len]; decide)
  have part (off : Nat) (v : Addr) (fits : off + 8 ≤ 64)
      (val : ∀ i : Fin 8, pinnedByte (0xd240 + (off+i.val)) = octet v i.val) :
      WordAt (ramWriteBytes m 0x1200000 bytes) (0x1200000#64 + BitVec.ofNat 64 off) v := by
    intro i hi
    have lt : off+i < bytes.size := by omega
    have src := LoaderSpan.read_get (bytes := bytes) (m := m) (a := 0x20c240)
      (by rw [len]) _ lt
    change (peek m (0x20c240#64 + BitVec.ofNat 64 (off+i))).getD 0 = _ at src
    have file := peek_window (r := m) (a := 0x20c240) (n := 64) (by decide) (by decide)
      (fun p low high => h p (.inr (by unfold inRO; omega))) (off+i) (by omega)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    refine (dst.byte _ lt).trans ?_
    rw [← src,file,ofFile_fixed (0xd240 + (off+i)) (by unfold configurable filterOffset; omega),← val ⟨i,hi⟩]
    rfl
  exact ⟨part 48 _ (by decide) (by decide +kernel),part 56 _ (by decide) (by decide +kernel)⟩

private theorem early_keep (r : Ram) : Frame TaskArea r (GrubBoot.earlyIdt pin r) := by
  unfold GrubBoot.earlyIdt
  dsimp only
  apply Frame.add32 ⟨by decide,fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide))⟩
  apply Frame.add16 ⟨by decide,fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide))⟩
  apply Frame.add64 ⟨by decide,fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide))⟩
  apply Frame.add64 ⟨by decide,fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide))⟩
  exact Frame.zeros _ ⟨by decide,fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide))⟩

private theorem installed_task (l : GrubBoot.Loader) (raw : Ram) :
    let r := ramWriteU32 (loaded raw) Kernel.Spec.PinnedKernel.pinnedKernel.bootMbMagicAddr 0x2badb002
    let r := ramWriteU32 r Kernel.Spec.PinnedKernel.pinnedKernel.bootMbInfoAddr l.info.toNat.toUInt32
    let r := ramWriteBytes r 0x1200000 (ramReadBytes r 0x20c240 64)
    let r := installBootPageTables c6iMetalLayout (zeroPhysRange ⟨c6iMetalLayout.pageTables.base,0x9000⟩ r)
    Available (GrubBoot.earlyIdt pin r) := by
  dsimp only
  apply Available.frame _ (early_keep _)
  apply Available.frame _ ((paging_frame _).mono
    (fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide))))
  apply Available.frame _ (Frame.zero_range _ _
    ⟨by decide,fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide))⟩)
  apply available_copy
  apply (loaded_immutable raw).frame
  apply Frame.add32
  · refine ⟨by decide,?_⟩
    intro p hp
    unfold imm inText inRO at hp
    exact .inl (show p.toNat < 0x20d20c by omega)
  apply Frame.u32
  refine ⟨by decide,?_⟩
  intro p hp
  unfold imm inText inRO at hp
  exact .inl (show p.toNat < 0x20d208 by omega)

theorem Available.longEntry {l : GrubBoot.Loader} {e : PlatformEnv} {s : X86.State Ram}
    (entry : GrubBoot.LongEntry pin l e s) : Available s.external := by
  obtain ⟨raw,out,_,_,_,load,he⟩ := entry
  change Elf.loadElf64 image c6iMetalLayout.kernelCode raw =
    some (out,KernelLinkMap.pinned.elfEntryPc) at load
  rw [load_selected] at load
  have eq := congrArg (fun x : Ram × Addr => x.1) (Option.some.inj load)
  change loaded raw = out at eq
  subst out
  rw [congrArg (fun x : X86.State Ram => x.external) he]
  exact installed_task l raw

def markBusy (m : Ram) := memStore m 0x1200030 (encodeBusyTssDescLo 0x1202000)

omit [Kernel.Proofs.NetworkConfig] in
theorem busy_word (m : Ram) : WordAt (markBusy m) 0x1200030 (encodeBusyTssDescLo 0x1202000) :=
  memStore_getElem?_self m 0x1200030 (encodeBusyTssDescLo 0x1202000) (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem busy_frame (m : Ram) : Frame (Outside 0x1200030 0x1200038) m (markBusy m) :=
  LoaderSpan.store_frame _ _ _ (outside_apart (by decide) (by decide) (by decide))

theorem busy_safe {w : InitialWorld} {l : GrubBoot.Loader} {orig : Ram}
    (h : GrubBoot.PrefixRamPreserved pin w l orig m) :
    GrubBoot.PrefixRamPreserved pin w l orig (markBusy m) := by
  have f (p : Addr) (hd : ¬ DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) : peek (markBusy m) p = peek m p := by
    apply busy_frame m
    by_cases lo : p.toNat < 0x1200030
    · exact .inl lo
    by_cases hi : 0x1200038 ≤ p.toNat
    · exact .inr hi
    exact (hd (.inr (.inl ⟨show 0x1200000 ≤ p.toNat by omega,
      show p.toNat < 0x1600000 by omega⟩))).elim
  constructor
  · intro p hd hs
    exact (f p hd).trans (h.1 p hd hs)
  · intro p hd hs
    change peek _ _ = _ ∨ peek _ _ = _
    rw [f p hd]
    exact h.2 p hd hs

end Kernel.Proofs.Direct.PrepTables
