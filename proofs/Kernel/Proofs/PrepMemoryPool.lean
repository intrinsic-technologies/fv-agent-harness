import Kernel.Proofs.BootFrames
import Kernel.Proofs.Loader
import Kernel.Spec.GrubBoot

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Elf
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {l : Loader} {w : InitialWorld} {e : PlatformEnv} {m r original : Ram}
variable {p : Addr} {s : GrubBoot.State}

theorem pool_retained (hp : c6iMetalLayout.ramfsPool.contains p) : retainedByte p = true := by
  change 0x100000000 ≤ p.toNat ∧ p.toNat < 0x100000000 + 43 * 2^30 at hp
  unfold retainedByte
  dsimp only
  rw [Bool.or_eq_true]
  right
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem pool_value (w : InitialWorld) (s : GrubBoot.State)
    (back : Backed original ⟨0x100000000,0x3f00000000⟩)
    (hp : c6iMetalLayout.ramfsPool.contains p) :
    some ((entryWorld w original s).bootHandoff.byte p) = peek original p := by
  have hi : 0x100000000 ≤ p.toNat ∧ p.toNat < 0x100000000 + 43 * 2^30 := hp
  have present : (peek original p).isSome := back p (by
    change 0x100000000 ≤ p.toNat ∧ p.toNat < 0x100000000 + 0x3f00000000
    omega)
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp present
  unfold InitialWorld.bootHandoff entryWorld
  dsimp only
  rw [pool_retained hp,ite_eq_left rfl,ite_eq_right (by omega)]
  change some ((peek original p).getD 0) = peek original p
  rw [hb]
  rfl

theorem pool_declared (w : InitialWorld) (hp : c6iMetalLayout.ramfsPool.contains p) :
    DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := .inr (.inr (.inr (.inl hp)))

theorem pool_not_mmio (hw : valid w) (hp : c6iMetalLayout.ramfsPool.contains p) :
    ¬ MmioMemory w p := by
  have lo : 0x100000000 ≤ p.toNat := hp.1
  unfold MmioMemory
  rw [nic_addr hw]
  change ¬ ((0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8000000+8192) ∨
    (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea600000+4096))
  omega

theorem pool_before_payload [NetworkConfig] (hw : valid w) (e : PlatformEnv) (r : Ram) :
    Frame c6iMetalLayout.ramfsPool.contains r
      (installBootPageTables w.layout
        (installBootTablesAndModules pin w e (bootSecretKeyLen w) (loaded r)).1) := by
  rw [hw.1.layoutIsC6iMetal]
  intro p hp
  have lo : 0x100000000 ≤ p.toNat := hp.1
  rw [paging_frame _ p (.inr (by omega)),install_frame hw _ _ _ p (.inr (.inr (by omega)))]
  exact loaded_frame _ p (by unfold inText inRO inData inBSS; omega)

theorem payload_same {P : Addr → Prop} (hw : valid w) (hf : Frame P m r) :
    Frame P (installWorldPayloads w m) (installWorldPayloads w r) := by
  have size := (key_length hw).2.1
  rw [payload_install hw,payload_install hw]
  intro p hp
  rw [peek_put _ _ _ _ _ (by omega),peek_put _ _ _ _ _ (by omega),
      peek_put _ _ _ _ _ (by omega),peek_put _ _ _ _ _ (by omega), hf p hp]

end Kernel.Proofs.Direct.PrepMemory
