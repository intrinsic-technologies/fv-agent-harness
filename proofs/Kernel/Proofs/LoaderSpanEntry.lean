import Kernel.Proofs.LoaderSpanModule
import Kernel.Proofs.BootFrames
import Kernel.Spec.GrubBoot

namespace Kernel.Proofs.Direct.LoaderSpan

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {s : PhysRange} {l : Loader} {env : PlatformEnv} {cpu : X86.State Ram}

theorem safe_writes (h : SafeSpan s) {a : Addr} {n : Nat}
    (zone : (0x200000 ≤ a.toNat ∧ a.toNat + n ≤ 0x62b000) ∨
      (0x1200000 ≤ a.toNat ∧ a.toNat + n ≤ 0x21a00000)) :
    Apart s.contains a n := by
  have endAddr : KernelLinkMap.pinned.bssEndAddr.toNat = 0x62b000 := rfl
  obtain ⟨_,_,zones⟩ := h
  refine ⟨by omega, ?_⟩
  intro p hp
  unfold PhysRange.contains at hp
  omega

theorem safe_page_tables (h : SafeSpan s) (p : Addr) (hp : s.contains p) : OutPT p := by
  have disjoint := (safe_disjoint h).2.2.2
  change 0x21a00000 ≤ s.base.toNat ∨ s.base.toNat + s.size ≤ 0x1a00000 at disjoint
  unfold PhysRange.contains at hp
  unfold OutPT Outside
  omega

theorem safe_early (h : SafeSpan s) (m : Ram) : Frame s.contains m (earlyIdt Kernel.Spec.PinnedKernel.pinnedKernel m) := by
  unfold earlyIdt
  dsimp only
  apply Frame.add32 (safe_writes h (by decide))
  apply Frame.add16 (safe_writes h (by decide))
  apply Frame.add64 (safe_writes h (by decide))
  apply Frame.add64 (safe_writes h (by decide))
  exact Frame.zeros _ (safe_writes h (by decide))

theorem read_size (m : Ram) (a : Addr) (n : Nat) : (ramReadBytes m a n).size = n := by
  have len := congrArg List.length (read_data m a n)
  rw [List.length_map, List.length_range, Array.length_toList] at len
  exact len

theorem safe_handoff_for (bytes : ByteArray) (h : SafeSpan s) (l : Loader) (raw : Ram) :
    let r := ramWriteU32 (loadSegments bytes raw) Kernel.Spec.PinnedKernel.pinnedKernel.bootMbMagicAddr 0x2badb002
    let r := ramWriteU32 r Kernel.Spec.PinnedKernel.pinnedKernel.bootMbInfoAddr l.info.toNat.toUInt32
    let r := ramWriteBytes r c6iMetalLayout.bootTables.base
      (ramReadBytes r KernelLinkMap.pinned.gdtTemplateAddr 64)
    let r := installBootPageTables c6iMetalLayout (zeroPhysRange ⟨c6iMetalLayout.pageTables.base,0x9000⟩ r)
    Frame s.contains raw (earlyIdt Kernel.Spec.PinnedKernel.pinnedKernel r) := by
  dsimp only
  refine Frame.trans ?_ (safe_early h _)
  refine Frame.trans ?_ ((paging_frame _).mono (safe_page_tables h))
  apply Frame.addRange (safe_writes h (by decide))
  apply Frame.addBytes
  · apply safe_writes h
    rw [read_size]
    decide
  apply Frame.add32 (safe_writes h (by decide))
  apply Frame.add32 (safe_writes h (by decide))
  exact (loadSegments_frame bytes raw).mono fun _ hp => safe_image h hp

variable [Kernel.Proofs.NetworkConfig]

theorem safe_handoff (h : SafeSpan s) (l : Loader) (raw : Ram) :
    let r := ramWriteU32 (loaded raw) Kernel.Spec.PinnedKernel.pinnedKernel.bootMbMagicAddr 0x2badb002
    let r := ramWriteU32 r Kernel.Spec.PinnedKernel.pinnedKernel.bootMbInfoAddr l.info.toNat.toUInt32
    let r := ramWriteBytes r c6iMetalLayout.bootTables.base
      (ramReadBytes r KernelLinkMap.pinned.gdtTemplateAddr 64)
    let r := installBootPageTables c6iMetalLayout (zeroPhysRange ⟨c6iMetalLayout.pageTables.base,0x9000⟩ r)
    Frame s.contains raw (earlyIdt Kernel.Spec.PinnedKernel.pinnedKernel r) :=
  safe_handoff_for image h l raw

theorem long_frame (entry : LongEntry pin l env cpu) :
    ∃ raw : Ram, Backed raw ⟨0x100000,0x3ff00000⟩ ∧
      Backed raw ⟨0x100000000,0x3f00000000⟩ ∧
      ∀ r : PhysRange, SafeSpan r → Frame r.contains raw cpu.external := by
  obtain ⟨raw,out,lo,hi,_,load,he⟩ := entry
  change Elf.loadElf64 image c6iMetalLayout.kernelCode raw =
    some (out,KernelLinkMap.pinned.elfEntryPc) at load
  rw [load_selected] at load
  have eq := congrArg (fun x : Ram × Addr => x.1) (Option.some.inj load)
  change loaded raw = out at eq
  subst out
  refine ⟨raw,lo,hi,?_⟩
  intro r safe
  have hm := congrArg (fun x : X86.State Ram => x.external) he
  rw [hm]
  exact safe_handoff safe l raw

end Kernel.Proofs.Direct.LoaderSpan
