import Kernel.Proofs.PrepRamKeep
import Kernel.Proofs.PrepJoinBacking

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepRam
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def FinalKeep (p : Addr) : Prop :=
  Keep p ∧ Outside 0x20d20c 0x20d210 p ∧ Outside 0x1200000 0x1204069 p

variable {w : InitialWorld} {cpu : X86.State Ram} {l : Loader} {m : Ram}
  {e tail : PlatformEnv} {s : GrubBoot.State} {model : PlatformState} {p : Addr}

private theorem early_header (r : Ram) :
    Frame (Outside 0x20d208 0x21a00000) r (earlyIdt pin r) := by
  unfold earlyIdt
  dsimp only
  apply Frame.add32 (outside_apart (by decide) (by decide) (by decide))
  apply Frame.add16 (outside_apart (by decide) (by decide) (by decide))
  apply Frame.add64 (outside_apart (by decide) (by decide) (by decide))
  apply Frame.add64 (outside_apart (by decide) (by decide) (by decide))
  exact Frame.zeros _ (outside_apart (by decide) (by decide) (by decide))

private theorem long_file (long : LongEntry pin l e cpu)
    (lt : p.toNat < 0x20d208) (file : inText p ∨ inRO p ∨ inData p) :
    peek cpu.external p = some (atPhysical p) := by
  obtain ⟨raw,out,_,_,_,load,he⟩ := long
  change Elf.loadElf64 image c6iMetalLayout.kernelCode raw =
    some (out,KernelLinkMap.pinned.elfEntryPc) at load
  rw [load_selected] at load
  have eq := congrArg (fun x : Ram × Addr => x.1) (Option.some.inj load)
  change loaded raw = out at eq
  subst out
  have hf : Frame (Outside 0x20d208 0x21a00000) (loaded raw) cpu.external := by
    rw [congrArg (fun x : X86.State Ram => x.external) he]
    refine Frame.trans ?_ (early_header _)
    refine Frame.trans ?_ ((paging_frame _).mono ?_)
    · apply Frame.addRange (outside_apart (by decide) (by decide) (by decide))
      apply Frame.addBytes
      · rw [LoaderSpan.read_size]
        exact outside_apart (by decide) (by decide) (by decide)
      have info : pin.bootMbInfoAddr = Kernel.Spec.PinnedKernel.pinnedBootMbInfoAddr := rfl
      have magic : pin.bootMbMagicAddr = Kernel.Spec.PinnedKernel.pinnedBootMbMagicAddr := rfl
      apply Frame.add32 (outside_apart (by rw [info]; decide) (by rw [info]; decide) (by decide))
      exact Frame.u32 _ _ (outside_apart (by rw [magic]; decide) (by rw [magic]; decide) (by decide))
    · intro q hq
      unfold OutPT Outside at *
      omega
  exact (hf p (.inl lt)).trans (peek_loaded_file _ _ file)

private def LowGap (p : Addr) : Prop :=
  (0x20bd97 ≤ p.toNat ∧ p.toNat < 0x20c000) ∨
  (0x20c578 ≤ p.toNat ∧ p.toNat < 0x20d000) ∨
  (0x1204069 ≤ p.toNat ∧ p.toNat < 0x1220000) ∨
  (0x1240000 ≤ p.toNat ∧ p.toNat < 0x1a00000)

omit [Kernel.Proofs.NetworkConfig] in
private theorem gap_declared (w : InitialWorld) (hp : LowGap p) :
    DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  unfold LowGap at hp
  by_cases code : p.toNat < 0x1200000
  · left
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    omega
  by_cases boot : p.toNat < 0x1600000
  · right; left
    change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000
    omega
  refine .inr (.inr (.inr (.inr (.inr (.inl (.inl ?_))))))
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  omega

private theorem ram_only (hb : Booted pin w tail model)
    (loc : p.toNat < 0x1a00000 ∨ 0xbc0000000 ≤ p.toNat) : ¬ MmioMemory w p := by
  unfold MmioMemory
  rw [nic_addr hb.1]
  change ¬ ((0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) ∨
    (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000))
  omega

private theorem low_gap (kept : Frame FinalKeep m s.cpu.external)
    (bank : Backed s.cpu.external ⟨0x100000,0x3ff00000⟩)
    (hb : Booted pin (entryWorld w m s) tail model) (hp : LowGap p) :
    peek s.cpu.external p = peek model.cpu.external p := by
  have decl := gap_declared w hp
  unfold LowGap at hp
  refine PrepJoin.retained_agree hb decl
    (ram_only (w := entryWorld w m s) hb (.inl (by omega))) ?_ ?_ ?_ ?_ ?_
  · simp only [retainedByte,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    omega
  · unfold Kept OutPT Outside
    omega
  · unfold inText inRO inData inBSS
    omega
  · intro off
    apply kept
    refine ⟨⟨off,?_⟩,?_,?_⟩
    · omega
    all_goals unfold Outside; omega
  · apply bank
    change 0x100000 ≤ p.toNat ∧ p.toNat < 0x40000000
    omega

theorem header_agree (long : LongEntry pin l e cpu)
    (kept : Frame FinalKeep cpu.external s.cpu.external)
    (bank : Backed s.cpu.external ⟨0x100000,0x3ff00000⟩)
    (hb : Booted pin (entryWorld w cpu.external s) tail model) :
    Frame (Window 0x200000 0xd208) model.cpu.external s.cpu.external := by
  intro p hp
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x20d208 at hp
  by_cases file : inText p ∨ inRO p ∨ inData p
  · have final : FinalKeep p := by
      refine ⟨keep_header ?_,.inl (by omega),.inl (by omega)⟩
      unfold Window
      omega
    obtain ⟨d,_,_,mem⟩ := (entry hb).memory
    rw [kept p final,long_file long hp.2 file,mem,
      install_keeps hb.1 _ _ p ⟨.inl hp.2,.inl (by omega),.inl (by omega)⟩,
      peek_loaded_file d.ram _ file]
  · apply low_gap kept bank hb
    unfold inText inRO inData at file
    unfold LowGap
    omega

theorem gap_agree (kept : Frame FinalKeep m s.cpu.external)
    (bank : Backed s.cpu.external ⟨0x100000,0x3ff00000⟩)
    (hb : Booted pin (entryWorld w m s) tail model) :
    Frame (Window 0x1204069 (0x1220000-0x1204069)) model.cpu.external s.cpu.external :=
  fun _ hp => low_gap kept bank hb (.inr (.inr (.inl hp)))

theorem dma_agree (kept : Frame FinalKeep m s.cpu.external)
    (bank : Backed s.cpu.external ⟨0x100000,0x3ff00000⟩)
    (hb : Booted pin (entryWorld w m s) tail model) :
    Frame (Window 0x1240000 (0x1a00000-0x1240000)) model.cpu.external s.cpu.external :=
  fun _ hp => low_gap kept bank hb (.inr (.inr (.inr hp)))

theorem slot_agree (long : LongEntry pin l e cpu)
    (kept : Frame FinalKeep cpu.external s.cpu.external)
    (hb : Booted pin (entryWorld w cpu.external s) tail model) (i : Fin 16) :
    Frame (c6iMetalLayout.slotRange i).contains model.cpu.external s.cpu.external := by
  intro p hp
  have decl : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := .inr (.inr (.inr (.inr (.inl ⟨i,hp⟩))))
  have bounds : 0xbc0000000 ≤ p.toNat ∧ p.toNat < 0x4000000000 :=
    ⟨Nat.le_trans (c6iMetalLayout_slotBounds i).1 hp.1,
     Nat.lt_of_lt_of_le hp.2 (c6iMetalLayout_slotBounds i).2.1⟩
  have unchanged : FinalKeep p := by
    refine ⟨⟨?_,.inr (.inr (.inr bounds.1))⟩,.inr (by omega),.inr (by omega)⟩
    change ¬ (0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000)
    omega
  refine PrepJoin.retained_agree hb decl
    (ram_only (w := entryWorld w cpu.external s) hb (.inr bounds.1)) ?_ ?_ ?_
    (fun _ => kept p unchanged) ?_
  · simp only [retainedByte,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    omega
  · exact ⟨.inr (.inr (by omega)),.inr (by omega),.inr (by omega)⟩
  · unfold inText inRO inData inBSS
    omega
  · rw [kept p unchanged]
    apply (long_backing long).2
    change 0x100000000 ≤ p.toNat ∧ p.toNat < 0x4000000000
    omega

end Kernel.Proofs.Direct.PrepRam
