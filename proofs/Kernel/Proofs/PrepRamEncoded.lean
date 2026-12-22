import Kernel.Proofs.PrepRam
import Kernel.Proofs.Access
import Kernel.Proofs.LoaderSpanEntry

namespace Kernel.Proofs.Direct.PrepRam
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Statement
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem later {a : Addr} {n : Nat} (lo : 0x20d208 ≤ a.toNat)
    (hi : a.toNat + n ≤ 2^64) : Apart imm a n := by
  refine ⟨hi,fun p hp => .inl ?_⟩
  unfold imm inText inRO at hp
  omega

variable [Kernel.Proofs.NetworkConfig]

private theorem early (m : Ram) : Frame imm m (GrubBoot.earlyIdt pin m) := by
  unfold GrubBoot.earlyIdt
  dsimp only
  apply Frame.add32 (later (by decide) (by decide))
  apply Frame.add16 (later (by decide) (by decide))
  apply Frame.add64 (later (by decide) (by decide))
  apply Frame.add64 (later (by decide) (by decide))
  exact Frame.zeros _ (later (by decide) (by decide))

theorem long_immutable {l : GrubBoot.Loader} {e : PlatformEnv} {s : RamState}
    (entry : GrubBoot.LongEntry pin l e s) : Immutable s.external := by
  obtain ⟨raw,out,_,_,_,load,he⟩ := entry
  change Elf.loadElf64 image c6iMetalLayout.kernelCode raw =
    some (out,KernelLinkMap.pinned.elfEntryPc) at load
  rw [load_selected] at load
  have eq := congrArg (fun x : Ram × Addr => x.1) (Option.some.inj load)
  change loaded raw = out at eq
  subst out
  rw [congrArg (fun x : RamState => x.external) he]
  change Immutable (GrubBoot.earlyIdt pin _)
  apply (loaded_immutable raw).frame
  refine Frame.trans ?_ (early _)
  have apart : ∀ p, imm p → OutPT p := by
    intro p hp
    unfold imm inText inRO at hp
    left
    omega
  refine Frame.trans ?_ ((paging_frame _).mono apart)
  apply Frame.addRange (later (by decide) (by decide))
  apply Frame.addBytes
  · rw [LoaderSpan.read_size]
    exact later (by decide) (by decide)
  apply Frame.add32 (later (a := Kernel.Spec.PinnedKernel.pinnedBootMbInfoAddr) (by decide) (by decide))
  exact Frame.u32 _ _ (later (a := Kernel.Spec.PinnedKernel.pinnedBootMbMagicAddr) (by decide) (by decide))

theorem encodedAt [Bindings] {s : RamState} {bs : List UInt8}
    (im : Immutable s.external) (hc : Encoded s.RIP bs) : BytesAt s s.RIP bs := by
  let b : BusCpu := {s with external := ⟨s.external,0,[],[]⟩}
  exact fun i hi => hc.bytes (s := b) im i hi

end Kernel.Proofs.Direct.PrepRam
