import Kernel.Proofs.PrepNmiBase
import Kernel.Proofs.LoaderSpanEntry

variable [Kernel.Proofs.NetworkConfig]

noncomputable section

namespace Kernel.Proofs.Direct.PrepNmi

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private def copyGdt (m : Ram) : Ram :=
  ramWriteBytes m 0x1200000 (ramReadBytes m 0x20c240 64)

private def afterCopy (m : Ram) : Ram :=
  GrubBoot.earlyIdt pin (installBootPageTables c6iMetalLayout
    (zeroPhysRange ⟨c6iMetalLayout.pageTables.base,0x9000⟩ m))

private def beforeCopy (l : GrubBoot.Loader) (raw : Ram) : Ram :=
  ramWriteU32 (ramWriteU32 (loaded raw) Kernel.Spec.PinnedKernel.pinnedKernel.bootMbMagicAddr 0x2badb002)
    Kernel.Spec.PinnedKernel.pinnedKernel.bootMbInfoAddr l.info.toNat.toUInt32

private theorem byte_copy (m : Ram) (h : Immutable m) (i : Nat) (hi : i < 64) :
    peek (copyGdt m) (0x1200000#64 + BitVec.ofNat 64 i) = some (pinnedByte (0xd240+i)) := by
  let b := ramReadBytes m 0x20c240 64
  have len : b.size = 64 := LoaderSpan.read_size _ _ _
  have idx : i < b.size := by omega
  have bytes := LoaderSpan.written m 0x1200000 b (by rw [len]; decide)
  have read : ramReadBytes m 0x20c240 b.size = b := by rw [len]
  have val := LoaderSpan.read_get read i idx
  have src := peek_window (r := m) (a := 0x20c240) (n := 64) (by decide) (by decide)
    (fun p lo high => h p (.inr (by unfold inRO; omega))) i hi
  change (peek m (0x20c240#64 + BitVec.ofNat 64 i)).getD 0 = _ at val
  refine (bytes.byte i idx).trans ?_
  rw [← val,src,ofFile_fixed (0xd240+i) (by unfold configurable filterOffset; omega)]
  rfl

private theorem gdt (m : Ram) (h : Immutable m) :
    WordAt (copyGdt m) 0x1200008 0x00af9b000000ffff ∧
    WordAt (copyGdt m) 0x1200010 0x00cf93000000ffff := by
  have part (j : Nat) (v : Addr) (hj : j ≤ 56)
      (word : ∀ i : Fin 8, pinnedByte (0xd240+(j+i.val)) = octet v i.val) :
      WordAt (copyGdt m) (0x1200000#64 + BitVec.ofNat 64 j) v := by
    intro i hi
    rw [BitVec.add_assoc,← BitVec.ofNat_add,byte_copy m h _ (by omega),word ⟨i,hi⟩]
  exact ⟨part 8 _ (by decide) (by decide +kernel),part 16 _ (by decide) (by decide +kernel)⟩

private theorem earlyGate (m : Ram) :
    WordAt (GrubBoot.earlyIdt pin m) (gateAddress true) (gateWord true) ∧
    WordAt (GrubBoot.earlyIdt pin m) (gateAddress true + 8) 0 := by
  have desc : encodeIdtGate (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries 2) 8 0 = (0x00208e0000087290,0) := by decide
  let a := gateAddress true
  let x := gateWord true
  let r := ramWriteU64 (ramWriteZeros m 0x1220000 32) a x
  let t := ramWriteU64 r (a+8) 0
  have skip (p : Addr) (hp : 0x1220030 ≤ p.toNat) (count : Nat)
      (fit : p.toNat + count ≤ 2^64) :
      Apart (fun q => q.toNat < 0x1220030) p count :=
    ⟨fit,fun _ h => .inl (Nat.lt_of_lt_of_le h hp)⟩
  have frame : Frame (fun q => q.toNat < 0x1220030) t (GrubBoot.earlyIdt pin m) := by
    unfold GrubBoot.earlyIdt
    rw [show pin.idtEntries = Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries from rfl,desc]
    dsimp only
    apply Frame.add32 (skip _ (by decide) _ (by decide))
    exact Frame.u16 _ _ (skip _ (by decide) _ (by decide))
  have lo : WordAt t a x := by
    have f := Frame.u64 (P := fun p => p.toNat < 0x1220028) r (a := a+8) 0
      ⟨by decide,fun _ hp => .inl hp⟩
    apply (written_word _ _ _).frame f
    intro i hi
    change (0x1220020#64 + BitVec.ofNat 64 i).toNat < 0x1220028
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  have high : WordAt t (a+8) 0 := written_word _ _ _
  refine ⟨lo.frame frame ?_,high.frame frame ?_⟩
  all_goals
    intro i hi
    simp only [a,gateAddress,↓reduceIte,BitVec.reduceAdd]
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega

private theorem keep (m : Ram) :
    Frame (Outside 0x1220000 0x1220036) m (GrubBoot.earlyIdt pin m) := by
  unfold GrubBoot.earlyIdt
  dsimp only
  apply Frame.add32 (outside_apart (by decide) (by decide) (by decide))
  apply Frame.add16 (outside_apart (by decide) (by decide) (by decide))
  apply Frame.add64 (outside_apart (by decide) (by decide) (by decide))
  apply Frame.add64 (outside_apart (by decide) (by decide) (by decide))
  exact Frame.zeros _ (outside_apart (by decide) (by decide) (by decide))

private theorem after_frame (m : Ram) :
    Frame (fun p => Outside 0x1220000 0x1220036 p ∧ p.toNat < 0x1a00000) m (afterCopy m) := by
  refine Frame.trans ?_ ((keep _).mono fun _ hp => hp.1)
  refine Frame.trans ?_ ((paging_frame _).mono fun _ hp => .inl hp.2)
  exact Frame.zero_range _ _ ⟨by decide,fun _ hp => .inl hp.2⟩

private theorem earlyInstalled (l : GrubBoot.Loader) (raw : Ram) :
    Installed true (afterCopy (copyGdt (beforeCopy l raw))) := by
  have code : Immutable (beforeCopy l raw) := by
    apply (loaded_immutable raw).frame
    unfold beforeCopy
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
  have g := gdt _ code
  unfold afterCopy
  refine ⟨g.1.frame (after_frame _) ?_,g.2.frame (after_frame _) ?_,
    (earlyGate _).1,(earlyGate _).2,by simp⟩
  all_goals
    intro i hi
    unfold Outside
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega

private theorem stack (l : GrubBoot.Loader) (raw : Ram) (early : Bool)
    (lo : GrubBoot.Backed raw ⟨0x100000,0x3ff00000⟩) :
    Backed early (afterCopy (copyGdt (beforeCopy l raw))) := by
  have frame : Frame (Scratch early) raw (afterCopy (copyGdt (beforeCopy l raw))) := by
    refine Frame.trans ?_ ((after_frame _).mono ?_)
    · unfold copyGdt beforeCopy
      apply Frame.addBytes
      · rw [LoaderSpan.read_size]
        exact ⟨by decide,fun _ hp => .inr (Nat.le_trans (by decide) hp.range.1)⟩
      apply Frame.add32 ⟨by decide,fun _ hp => .inr (Nat.le_trans (by decide) hp.range.1)⟩
      apply Frame.add32 ⟨by decide,fun _ hp => .inr (Nat.le_trans (by decide) hp.range.1)⟩
      apply (loaded_frame _).mono
      intro p hp
      have := hp.range
      unfold inText inRO inData inBSS
      omega
    · intro p hp
      cases early <;> simp only [Scratch,top,Outside,Bool.false_eq_true,↓reduceIte] at * <;> omega
  apply Backed.frame _ frame
  intro p hp
  exact lo p ⟨Nat.le_trans (by decide) hp.range.1,Nat.lt_of_lt_of_le hp.range.2 (by decide)⟩

variable {e : PlatformEnv} {l : GrubBoot.Loader} {s : Cpu}

theorem longMemory (h : GrubBoot.LongEntry pin l e s) :
    Installed true s.external ∧ ∀ early, Backed early s.external := by
  obtain ⟨raw,out,lo,_,_,load,he⟩ := h
  change Elf.loadElf64 image c6iMetalLayout.kernelCode raw =
    some (out,KernelLinkMap.pinned.elfEntryPc) at load
  rw [load_selected] at load
  have eq := congrArg (fun x : Ram × Addr => x.1) (Option.some.inj load)
  change loaded raw = out at eq
  subst out
  have hm := congrArg (fun x : Cpu => x.external) he
  rw [hm]
  exact ⟨earlyInstalled l raw,fun early => stack l raw early lo⟩

theorem Context.longEntry (h : GrubBoot.LongEntry pin l e s) : Context true s := by
  obtain ⟨installed,back⟩ := longMemory h
  obtain ⟨_,_,_,_,_,_,he⟩ := h
  refine ⟨⟨?_,?_,by simp,?_,installed⟩,back true,?_,?_,?_,?_,?_⟩
  all_goals rw [he]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · have nt (x : Addr) : ((x &&& 0x8d5#64) ||| 2#64).extractLsb' 14 1 = 0 := by bv_kernel
    exact nt s.RFLAGS
  · have vm (x : Addr) : ((x &&& 0x8d5#64) ||| 2#64).extractLsb' 17 1 = 0 := by bv_kernel
    exact vm s.RFLAGS
  · intro _
    simp only [regRsp,GrubBoot.longCpu,GrubBoot.longGpr,Vector.getElem_ofFn]
    rfl

end Kernel.Proofs.Direct.PrepNmi
