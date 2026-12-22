import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.BootFrames
import Kernel.Proofs.ConfiguredImage
import Kernel.Proofs.Initial
import Kernel.Spec.Guarantees.Tx

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

theorem install_keeps (hw : valid w) (e : PlatformEnv) (r : Ram) :
    Frame (fun p => Kept p ∧ OutPT p ∧ (p.toNat < 0x100000000 ∨ 0x100801000 ≤ p.toNat))
      (loaded r) (installed w e r) := by
  unfold installed
  rw [hw.1.layoutIsC6iMetal]
  exact ((install_frame hw _ _ _).mono (fun _ hp => hp.1)).trans
    (((paging_frame _).mono (fun _ hp => hp.2.1)).trans
      ((payload_frame hw _).mono (fun _ hp => hp.2.2)))

theorem boot_immutable (hb : Booted pin w e b) : Immutable b.cpu.external := by
  obtain ⟨d,_,_,hm⟩ := (entry hb).memory
  rw [hm]
  apply (loaded_immutable d.ram).frame
  apply (install_keeps hb.1 e _).mono
  intro p hp
  unfold imm inText inRO at hp
  unfold Kept OutPT Outside
  omega

theorem cfg_static {r : Ram} (h : Immutable r) :
    ramReadBytes r 0x20c3c0#64 24 = selectedDestination.bytes := by
  have frame : Frame imm (loaded {}) r :=
    fun p hp => (h p hp).trans (loaded_immutable {} p hp).symm
  refine (frame.read_slice _ _ ?_).trans (Configured.contents selectedDestination {}).read
  intro i hi
  apply Or.inr
  change inRO (BitVec.ofNat 64 0x20c3c0 + BitVec.ofNat 64 i)
  unfold inRO
  rw [← BitVec.ofNat_add, addr_nat (by omega)]
  omega

theorem boot_image (hb : Booted pin w e b) :
    (∀ p v, Elf.ElfReadOnlyByte pin.kernelBytes p v → PhysicalMemory.read b.cpu.external p = some v) ∧
    Elf.ElfExecutableAddr pin.kernelBytes b.cpu.RIP ∧
    ramReadBytes b.cpu.external KernelLinkMap.pinned.filterCfgAddr 24 = Kernel.Proofs.selectedDestination.bytes := by
  have h := boot_immutable hb
  refine ⟨h.spec, ?_, cfg_static h⟩
  rw [executable_iff, (entry hb).rip]
  exact ⟨by decide, by decide⟩

def Zeros (m : Ram) : Prop := ∀ p, inBSS p → peek m p = some 0

omit [Kernel.Proofs.NetworkConfig] in
theorem Zeros.frame {m r : Ram} (h : Frame inBSS m r) (hz : Zeros m) : Zeros r :=
  fun p hp => (h p hp).trans (hz p hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem bss_apart {a : Addr} {n : Nat} (h : a.toNat + n ≤ 0x20d210 ∨
    (0x62a9f0 ≤ a.toNat ∧ a.toNat+n ≤ 2^64)) : Apart inBSS a n := by
  refine ⟨by omega,?_⟩
  intro p hp
  unfold inBSS at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem modules_bss (hw : valid w) (k : Nat) (m : Ram) :
    Frame inBSS m (installBootModules w 0x802000#64 k m).1 := by
  have hc : Apart inBSS 0xd00000#64 w.elfController.size := by
    have h := hw.1.controllerElfValid.2.1
    apply bss_apart
    exact .inr ⟨by decide,show 0xd00000 + w.elfController.size ≤ 2^64 by omega⟩
  unfold installBootModules
  dsimp only
  apply Frame.addZeros
  · exact bss_apart (by decide)
  apply Frame.add32
  · exact bss_apart (by decide)
  apply Frame.add32
  · exact bss_apart (by decide)
  apply Frame.addBytes hc
  apply Frame.add32
  · exact bss_apart (by decide)
  exact Frame.zeros _ (bss_apart (by decide))

omit [Kernel.Proofs.NetworkConfig] in
theorem zero_bss (m : Ram) :
    Zeros (zeroPhysRange ⟨0x20d210#64,0x1200000-0x20d210⟩ m) := by
  intro p hp
  rw [peek_zero_range _ _ _ (by decide), ite_eq_left]
  change 0x20d210 ≤ p.toNat ∧ p.toNat < 0x1200000
  unfold inBSS at hp
  omega

theorem install_bss (hw : valid w) (e : PlatformEnv) (m : Ram) :
    Zeros (installBootTablesAndModules pin w e (bootSecretKeyLen w) m).1 := by
  have hs := hw.1.serviceElfValid.2.1
  have ht := hw.1.toolsElfValid.2.1
  change Zeros (installBootTablesAndModules Kernel.Spec.PinnedKernel.pinnedKernel w e (bootSecretKeyLen w) m).1
  unfold installBootTablesAndModules
  rw [hw.1.layoutIsC6iMetal]
  dsimp only
  refine Zeros.frame (Frame.u32 _ _ ?_) ?_
  · exact bss_apart (by decide)
  refine Zeros.frame (Frame.u32 _ _ ?_) ?_
  · exact bss_apart (by decide)
  refine Zeros.frame (Frame.u32 _ _ ?_) ?_
  · exact bss_apart (by decide)
  refine Zeros.frame (Frame.u32 _ _ ?_) ?_
  · exact bss_apart (by decide)
  refine Zeros.frame (Frame.u32 _ _ ?_) ?_
  · exact bss_apart (by decide)
  refine Zeros.frame (Frame.u32 _ _ ?_) ?_
  · exact bss_apart (by decide)
  refine Zeros.frame (modules_bss hw _ _) ?_
  refine Zeros.frame (Frame.u32 _ _ ?_) ?_
  · exact bss_apart (by decide)
  refine Zeros.frame (Frame.u32 _ _ ?_) ?_
  · exact bss_apart (by decide)
  refine Zeros.frame (Frame.u32 _ _ ?_) ?_
  · exact bss_apart (by decide)
  refine Zeros.frame (Frame.u32 _ _ ?_) ?_
  · exact bss_apart (by decide)
  have s : Apart inBSS 0x900000#64 w.elfService.size :=
    bss_apart (.inr ⟨by decide,show 0x900000+w.elfService.size ≤ 2^64 by omega⟩)
  have t : Apart inBSS 0xb00000#64 w.elfTools.size :=
    bss_apart (.inr ⟨by decide,show 0xb00000+w.elfTools.size ≤ 2^64 by omega⟩)
  refine Zeros.frame (Frame.bytes _ _ t) ?_
  refine Zeros.frame (Frame.bytes _ _ s) ?_
  refine Zeros.frame (Frame.u64 _ _ ?_) ?_
  · exact bss_apart (by decide)
  refine Zeros.frame (Frame.fold _ _ ?_) ?_
  · intro i hi r
    have a : Apart inBSS 0x801000#64 32 := bss_apart (by decide)
    exact Frame.write _ _ _ ((a.sub i 1 (by decide) hi).not_mem (by decide))
  exact zero_bss _

theorem boot_bss (hb : Booted pin w e b) : Zeros b.cpu.external := by
  obtain ⟨_,_,_,hr⟩ := (entry hb).memory
  rw [hr,installed,hb.1.1.layoutIsC6iMetal]
  exact Zeros.frame ((payload_frame hb.1 _).mono (by intro p hp; unfold inBSS at hp; omega))
    (Zeros.frame ((paging_frame _).mono (by
      intro p hp
      unfold inBSS at hp
      unfold OutPT Outside
      omega)) (install_bss hb.1 e _))

omit [Kernel.Proofs.NetworkConfig] in
theorem zero_word {m : Ram} (hz : Zeros m) {a : Nat} (h : 0x20d210 ≤ a) (h' : a+8 ≤ 0x62a9f0) :
    ramReadU64 m (BitVec.ofNat 64 a) = 0#64 := by
  refine (read_word8_of_peek _ _ (fun _ => 0) ?_).trans (by decide)
  intro i hi
  apply hz
  unfold inBSS
  rw [← BitVec.ofNat_add, addr_nat (by omega)]
  omega

theorem initial_counts (hb : Booted pin w e b) :
    Tx.txFramesCounterVal KernelLinkMap.pinned b = 0 ∧
    Tx.txBytesCounterVal KernelLinkMap.pinned b = 0 := by
  have hz := boot_bss hb
  exact ⟨congrArg BitVec.toNat (zero_word hz (a := 0x62a988) (by decide) (by decide)),
         congrArg BitVec.toNat (zero_word hz (a := 0x62a990) (by decide) (by decide))⟩

theorem initial_mac (hb : Booted pin w e b) :
    ramReadBytes b.cpu.external KernelLinkMap.pinned.adoptedMacAddr 6 = PacketFilter.zeroMac.toBytes := by
  refine (read_slice_of_peek _ _ _ (fun _ => 0) ?_).trans (by decide)
  intro i hi
  apply boot_bss hb
  change inBSS (BitVec.ofNat 64 0x62a9c6 + BitVec.ofNat 64 i)
  unfold inBSS
  rw [← BitVec.ofNat_add,addr_nat (by omega)]
  omega

end Kernel.Proofs.Direct
