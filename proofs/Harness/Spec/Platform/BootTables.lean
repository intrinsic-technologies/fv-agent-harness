import Harness.Spec.Platform.BootMemory

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.Device
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement

namespace Boot
variable {w : InitialWorld} {a p : BitVec 64} {m : Ram} {val : Option UInt8}

private theorem small_addr {base n i : Nat} (low : base + n ≤ 0x1600000) (hi : i < n) :
    (BitVec.ofNat 64 base + BitVec.ofNat 64 i).toNat < 0x1600000 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem tables [deployment : Harness.Spec.Deployment] (hw : w.ValidFor large.layout large.netCfg) (env : PlatformEnv) (keyLen : Nat)
    (ha : 0x1600000 ≤ a.toNat) (h : Holds a val m) :
    Holds a val (installBootTablesAndModules large w env keyLen m).1 := by
  have hwl : w.layout = c6iMetalLayout := hw.2.1
  have hkc : w.layout.kernelCode.base = 0x200000#64 := by rw [hwl]; rfl
  have hbt : w.layout.bootTables.base = 0x1200000#64 := by rw [hwl]; rfl
  have hp1sz : w.elfService.size ≤ 0x180000 := hw.1.serviceElfValid.2.1
  have hp2sz : w.elfTools.size ≤ 0x180000 := hw.1.toolsElfValid.2.1
  unfold installBootTablesAndModules
  extract_lets gdtPa idtPa tssPa nmiTop ist1Top kstackBase kstackTop kstackRsp tssDescLo gdtList
    mGdt mIdtZero mIdt mTss mRsp0 mIst1 mIst2 mIopbOff mIopb mStack r6b loadEnd r6c
    mbBase mbiPa paramsPa modsPa m0Pa m1Pa r7a r7 r8 r9 r10 r11 r12 r13
  have haddr : mbiPa = 0x800000#64 := by unfold mbiPa mbBase; rw [hkc]; rfl
  have hmods : modsPa = 0x802000#64 := by unfold modsPa mbBase; rw [hkc]; rfl
  have htss : tssPa = 0x1202000#64 := by unfold tssPa tssBase; rw [hbt]; rfl
  have hidt : idtPa = 0x1201000#64 := by unfold idtPa idtBase; rw [hbt]; rfl
  have hstack : kstackRsp = 0x123fff8#64 := by
    unfold kstackRsp kstackTop kernelStackTop; rw [hbt]; rfl
  have hkbase : kstackBase = 0x1220000#64 := by unfold kstackBase; rw [hbt]; rfl
  have hparams : paramsPa = 0x801000#64 := by unfold paramsPa mbBase; rw [hkc]; rfl
  have h0 : m0Pa.toNat = 0x900000 := by unfold m0Pa mbBase; rw [hkc]; rfl
  have h1 : m1Pa.toNat = 0xb00000 := by unfold m1Pa mbBase; rw [hkc]; rfl
  have prior : Holds a val r13 := by
    iterate 4 refine keep32 ha (by rw [hmods]; decide) ?_
    refine keep_bytes ha (by rw [h1]; omega) (keep_bytes ha (by rw [h0]; omega) ?_)
    refine keep64 ha (by rw [hparams]; decide) ?_
    refine keep_fold (fun i hi _ => keep_byte ha ?_) ?_
    · rw [hparams]
      exact small_addr (base := 0x801000) (n := 32) (by decide) hi
    unfold r6c zeroPhysRange
    refine keep_fold (fun i hi _ => keep_byte ha ?_) ?_
    · change i < w.layout.bootTables.base.toNat - loadEnd.toNat at hi
      rw [hbt] at hi
      change i < 0x1200000 - 0x20d210 at hi
      exact small_addr (base := 0x20d210) (n := 0x1200000 - 0x20d210) (by decide) hi
    refine keep64 ha (by rw [hstack]; decide) ?_
    refine keep_zeros ha (by rw [hkbase]; decide) ?_
    refine keep_fold (fun i hi _ => keep_byte ha ?_) ?_
    · rw [htss]
      exact small_addr (base := 0x1202068) (n := 8193) (by decide) hi
    refine keep16 ha (by rw [htss]; decide) ?_
    iterate 3 refine keep64 ha (by rw [htss]; decide) ?_
    refine keep_zeros ha (by rw [htss]; decide) ?_
    refine keep_list (fun r i _ step => keep64 ha ?_ (keep64 ha ?_ step)) ?_
    · rw [hidt]
      have := i.isLt
      have eight : (8 : BitVec 64).toNat = 8 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [hidt]
      have := i.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine keep_zeros ha (by rw [hidt]; decide) ?_
    refine keep_list (fun r i hi => keep64 ha ?_) h
    have : i < 8 := List.mem_range.mp hi
    unfold gdtPa gdtBase
    rw [hbt]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have fresh : Holds a val (installBootModules w modsPa keyLen r13).1 := by
    rw [hmods]
    exact keep_pinned hw.1 ha prior _
  refine keep32 ha (by
    change Kernel.Spec.PinnedKernel.pinnedBootMbInfoAddr.toNat + 4 ≤ 0x1600000
    decide) ?_
  refine keep32 ha (by
    change Kernel.Spec.PinnedKernel.pinnedBootMbMagicAddr.toNat + 4 ≤ 0x1600000
    decide) ?_
  iterate 4 refine keep32 ha (by rw [haddr]; decide) ?_
  exact fresh

end Boot
end JobChannel.HTTPS.Agent.Device
