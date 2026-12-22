import Kernel.Proofs.PrepJoinSuccess
import Kernel.Proofs.PrepJoinPages
import Kernel.Proofs.PrepMemoryJoin

namespace Kernel.Proofs.Direct.PrepJoin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e tail : PlatformEnv} {l : Loader} {hw : Hardware}
variable {cpu : RamState} {s : GrubBoot.State} {model : PlatformState}

theorem TableImage.pages {m r : Ram} (h : TableImage m r) : Frame BootPT.area m r := by
  apply h.retained.mono
  intro p hp
  unfold BootPT.area at hp
  refine ⟨⟨fun bad => ?_,.inr (.inr (.inl ⟨by omega,hp.2⟩))⟩,.inr (by omega),.inr (by omega)⟩
  have := bad.range
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem Entry.pages (h : Entry w e l hw cpu.external s) (long : LongEntry pin l e cpu)
    (boot : Booted pin (entryWorld w cpu.external s) tail model) :
    Frame BootPT.area model.cpu.external s.cpu.external := by
  have backed : Backed cpu.external c6iMetalLayout.pageTables :=
    PrepRam.low_backed (PrepRam.long_backing long).1 (by decide) (by decide)
  exact fun p hp => (pages_agree long boot backed h.tables.pages p hp).symm

theorem Entry.file (h : Entry w e l hw cpu.external s) (i : PrepPlan.Inputs w e l hw cpu)
    (suffix : Suffix e tail s) (boot : Booted pin (entryWorld w cpu.external s) tail model) :
    Frame (fun p => c6iMetalLayout.kernelCode.contains p ∨ c6iMetalLayout.ramfsPool.contains p)
      model.cpu.external s.cpu.external := by
  have data := h.placed.memory i.world (PrepRam.long_backing i.long).2 suffix boot
  rintro p (code | pool)
  · change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000 at code
    by_cases head : p.toNat < 0x20d208
    · exact PrepRam.header_agree i.long h.tables.retained h.bank boot p ⟨code.1,head⟩
    by_cases tags : p.toNat < 0x20d210
    · exact h.tags boot p ⟨by omega,tags⟩
    exact data p (.inl ⟨by omega,code.2⟩)
  · exact data p (.inr pool)

theorem Entry.stacks {m : Ram} (h : Entry w e l hw m s)
    (boot : Booted pin (entryWorld w m s) tail model) :
    Frame (Window 0x1204069 (0x1a00000-0x1204069)) model.cpu.external s.cpu.external := by
  intro p hp
  change 0x1204069 ≤ p.toNat ∧ p.toNat < 0x1a00000 at hp
  by_cases gap : p.toNat < 0x1220000
  · exact PrepRam.gap_agree h.tables.retained h.bank boot p ⟨hp.1,gap⟩
  by_cases stack : p.toNat < 0x1240000
  · exact h.stack boot p ⟨by omega,stack⟩
  exact PrepRam.dma_agree h.tables.retained h.bank boot p ⟨by omega,hp.2⟩

theorem Entry.outsideDescriptors (h : Entry w e l hw cpu.external s)
    (i : PrepPlan.Inputs w e l hw cpu) (suffix : Suffix e tail s)
    (boot : Booted pin (entryWorld w cpu.external s) tail model) :
    Frame (fun p => DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p ∧ ¬ MmioMemory w p ∧
      ¬ (DescriptorTables c6iMetalLayout).contains p) model.cpu.external s.cpu.external := by
  rintro p ⟨decl,ram,out⟩
  rcases decl with code | tables | pages | pool | ⟨j,hj⟩ | (dma | bar) | uart
  · exact h.file i suffix boot p (.inl code)
  · change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000 at tables
    change ¬ (0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069) at out
    apply h.stacks boot
    change 0x1204069 ≤ p.toNat ∧ p.toNat < 0x1a00000
    omega
  · exact h.pages i.long boot p pages
  · exact h.file i suffix boot p (.inr pool)
  · exact PrepRam.slot_agree i.long h.tables.retained boot j p hj
  · change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000 at dma
    exact h.stacks boot p ⟨by omega,dma.2⟩
  · exact (ram (.inl bar)).elim
  · exact (ram (.inr uart)).elim

end Kernel.Proofs.Direct.PrepJoin
