import Kernel.Proofs.PageBackingPresent
import Kernel.Proofs.LoaderSpanEntry

namespace Kernel.Proofs.Direct.PrepRam
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {m : Ram} {p : Addr}

private theorem write_present (a : Addr) (v : UInt8) (h : (peek m p).isSome) :
    (peek (PhysicalMemory.write m a v) p).isSome := by
  rw [peek_write]
  split
  · rfl
  · exact h

private theorem block_present (a n : Nat) (v : Nat → UInt8) (h : (peek m p).isSome) :
    (peek (put m a n v) p).isSome := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [put_succ]
    exact write_present _ _ ih

variable [Kernel.Proofs.NetworkConfig]

private theorem early_present (h : (peek m p).isSome) :
    (peek (earlyIdt pin m) p).isSome := by
  unfold earlyIdt
  dsimp only
  unfold ramWriteU64 ramWriteU32 ramWriteU16
  iterate 22 apply write_present
  rw [writeZeros_eq]
  exact block_present _ _ _ h

private theorem install_present (l : Loader) (h : (peek m p).isSome) :
    let r := ramWriteU32 (loaded m) Kernel.Spec.PinnedKernel.pinnedKernel.bootMbMagicAddr 0x2badb002
    let r := ramWriteU32 r Kernel.Spec.PinnedKernel.pinnedKernel.bootMbInfoAddr l.info.toNat.toUInt32
    let r := ramWriteBytes r c6iMetalLayout.bootTables.base
      (ramReadBytes r KernelLinkMap.pinned.gdtTemplateAddr 64)
    let r := installBootPageTables c6iMetalLayout (zeroPhysRange ⟨c6iMetalLayout.pageTables.base,0x9000⟩ r)
    (peek (earlyIdt pin r) p).isSome := by
  dsimp only
  apply early_present
  apply PageBacking.paging
  rw [peek_zero_range _ _ _ (by decide)]
  split
  · rfl
  rw [writeBytes_eq]
  apply block_present
  unfold ramWriteU32 ramWriteU16
  iterate 8 apply write_present
  unfold loaded segment
  iterate 6 apply block_present
  exact h

theorem long_backing {l : Loader} {e : PlatformEnv} {s : RamState}
    (entry : LongEntry pin l e s) :
    Backed s.external ⟨0x100000,0x3ff00000⟩ ∧
    Backed s.external ⟨0x100000000,0x3f00000000⟩ := by
  obtain ⟨raw,out,lo,hi,_,load,he⟩ := entry
  change Elf.loadElf64 image c6iMetalLayout.kernelCode raw =
    some (out,KernelLinkMap.pinned.elfEntryPc) at load
  rw [load_selected] at load
  have eq := congrArg (fun x : Ram × Addr => x.1) (Option.some.inj load)
  change loaded raw = out at eq
  subst out
  rw [he]
  exact ⟨fun p hp => install_present l (lo p hp),fun p hp => install_present l (hi p hp)⟩

end Kernel.Proofs.Direct.PrepRam
