import Kernel.Proofs.FamilyVmPhysMmapPage
import Kernel.Proofs.FamilyVmPhysMmapBad

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.UserAlloc (cursor4K cursor4K_nat cursor2M cursor2M_nat pageUp hugeUp)
open Kernel.Proofs.Direct.UserImage (hugePages hugePages_bound)
open Kernel.Spec.PageTable (hugeBytes)
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem below33 (a : Addr) : a >>> 33 = 0 ↔ a.toNat < 0x200000000 := by
  rw [addr_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  change a.toNat / 2^33 = 0 ↔ _
  omega

theorem aligned2M (a : Addr) : a <<< 43 = 0 ↔ a.toNat % 0x200000 = 0 := by
  rw [addr_eq,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  change a.toNat * 2^43 % 2^64 = 0 ↔ _
  omega

theorem addrPos {a : Addr} (h : a ≠ 0) : 0 < a.toNat := by
  rcases Nat.eq_zero_or_pos a.toNat with z | p
  · exact absurd (addr_eq.mpr (by rw [z]; rfl)) h
  · exact p

theorem fixIns (A : Addr) (hlo : A.toNat < 0x200000000)
    (ins : ¬ (0xfffffffefc110000#64 + A).toNat < (0xfffffffffe110000#64 : Addr).toNat) :
    0x102000000 ≤ A.toNat ∧ A.toNat < 0x103ef0000 := by
  rw [BitVec.toNat_add,show (0xfffffffefc110000#64 : Addr).toNat = 0xfffffffefc110000 from rfl,
    show (0xfffffffffe110000#64 : Addr).toNat = 0xfffffffffe110000 from rfl] at ins
  omega

theorem fixFits (A L : Addr) (win : 0x102000000 ≤ A.toNat ∧ A.toNat < 0x103ef0000)
    (fits : ¬ (0x102000000#64 - A + 0x1ef0000#64).toNat < L.toNat) :
    L.toNat ≤ 0x103ef0000 - A.toNat := by
  have eq : 0x102000000#64 - A + 0x1ef0000#64 = BitVec.ofNat 64 (0x103ef0000 - A.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,BitVec.toNat_sub,show (0x102000000#64 : Addr).toNat = 0x102000000 from rfl,
      show (0x1ef0000#64 : Addr).toNat = 0x1ef0000 from rfl,addr_nat (by omega)]
    omega
  rw [eq,addr_nat (by omega)] at fits
  omega

theorem fixRange (A L : Addr) (win : 0x102000000 ≤ A.toNat ∧ A.toNat < 0x103ef0000)
    (hL : 0 < L.toNat) (hL2 : L.toNat ≤ 0x103ef0000 - A.toNat) (hA : A.toNat % 4096 = 0) :
    ∃ a z : Nat, A = cursor4K a ∧ pageUp L + A = cursor4K z ∧ a < z ∧ z ≤ 16384 := by
  obtain ⟨qa,hqa⟩ : ∃ qa, A.toNat = 4096 * qa := ⟨A.toNat / 4096,by omega⟩
  obtain ⟨n,hn⟩ : ∃ n, (L.toNat + 4095) / 4096 = n := ⟨_,rfl⟩
  have hn1 : L.toNat ≤ 4096 * n ∧ 4096 * n < L.toNat + 4096 := by omega
  have pu := Direct.UserAlloc.pageUp_nat L (by omega)
  rw [hn] at pu
  clear hn hA
  refine ⟨qa - 0x100000,qa + n - 0x100000,?_,?_,by omega,by omega⟩
  · apply BitVec.eq_of_toNat_eq
    rw [cursor4K_nat (by omega)]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,pu,cursor4K_nat (by omega)]
    omega

theorem fixedFitsOf (A L : Addr) (lo : A >>> 33 = 0) (L0 : L ≠ 0) (al : A <<< 52 = 0)
    (ins : ¬ (0xfffffffefc110000#64 + A).toNat < (0xfffffffffe110000#64 : Addr).toNat)
    (fits : ¬ (0x102000000#64 - A + 0x1ef0000#64).toNat < L.toNat) :
    ∃ a z : Nat, A = cursor4K a ∧ pageUp L + A = cursor4K z ∧ a < z ∧ z ≤ 16384 := by
  have hlo : A.toNat < 0x200000000 := (below33 A).mp lo
  have win := fixIns A hlo ins
  exact fixRange A L win (addrPos L0) (fixFits A L win fits) ((Direct.UserAlloc.aligned_iff A).mp al)

theorem hugeWin (i : Fin 16) (A L : Addr) (hhi : 0x200000000 ≤ A.toNat)
    (gt : ¬ (bump (hugeBytes i) + 0x200000000#64).toNat ≤ A.toNat)
    (fits : ¬ (bump (hugeBytes i) + 0x200000000#64 - A).toNat < L.toNat) :
    A.toNat < 0x200000000 + hugeBytes i ∧ L.toNat ≤ 0x200000000 + hugeBytes i - A.toNat := by
  have edge : (bump (hugeBytes i) + 0x200000000#64).toNat = 0x200000000 + hugeBytes i :=
    Direct.UserAlloc.Unmap.edge_nat i
  rw [edge] at gt
  have eq : bump (hugeBytes i) + 0x200000000#64 - A =
      BitVec.ofNat 64 (0x200000000 + hugeBytes i - A.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have hB := (hugeBytesNat i).2.1
    rw [BitVec.toNat_sub,edge,addr_nat (by omega)]
    omega
  have hB := (hugeBytesNat i).2.1
  rw [eq,addr_nat (by omega)] at fits
  omega

theorem hugeRangeOf (i : Fin 16) (A L : Addr) (hhi : 0x200000000 ≤ A.toNat)
    (win : A.toNat < 0x200000000 + hugeBytes i) (hL : 0 < L.toNat)
    (hL2 : L.toNat ≤ 0x200000000 + hugeBytes i - A.toNat) (hA : A.toNat % 0x200000 = 0) :
    ∃ a z : Nat, A = cursor2M a ∧ hugeUp L + A = cursor2M z ∧ a < z ∧ z ≤ hugePages i := by
  obtain ⟨_,hB,hp⟩ := hugeBytesNat i
  have hb16 := hugePages_bound i
  obtain ⟨qa,hqa⟩ : ∃ qa, A.toNat = 0x200000 * qa := ⟨A.toNat / 0x200000,by omega⟩
  obtain ⟨n,hn⟩ : ∃ n, (L.toNat + 0x1fffff) / 0x200000 = n := ⟨_,rfl⟩
  have hn1 : L.toNat ≤ 0x200000 * n ∧ 0x200000 * n < L.toNat + 0x200000 := by omega
  have hu := Direct.UserAlloc.hugeUp_nat L (by omega)
  rw [hn] at hu
  clear hn hA
  refine ⟨qa - 0x1000,qa + n - 0x1000,?_,?_,by omega,by omega⟩
  · apply BitVec.eq_of_toNat_eq
    rw [cursor2M_nat (by omega)]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,hu,cursor2M_nat (by omega)]
    omega

theorem hugeFitsOf (i : Fin 16) (A L : Addr) (hi : A >>> 33 ≠ 0) (L0 : L ≠ 0) (al : A <<< 43 = 0)
    (gt : ¬ (bump (hugeBytes i) + 0x200000000#64).toNat ≤ A.toNat)
    (fits : ¬ (bump (hugeBytes i) + 0x200000000#64 - A).toNat < L.toNat) :
    ∃ a z : Nat, A = cursor2M a ∧ hugeUp L + A = cursor2M z ∧ a < z ∧ z ≤ hugePages i := by
  have hhi : 0x200000000 ≤ A.toNat := by
    rcases Nat.lt_or_ge A.toNat 0x200000000 with h | h
    · exact absurd ((below33 A).mpr h) hi
    · exact h
  have w := hugeWin i A L hhi gt fits
  exact hugeRangeOf i A L hhi w.1 (addrPos L0) w.2 ((aligned2M A).mp al)

theorem mmapCover (i : Fin 16) (s : TraceStates) (j : Nat) :
    MmapBad s j ∨ MmapMisaligned s j ∨ MmapOutside s j ∨ MmapTooLong s j ∨ MmapFixedFits s j ∨
    HugeMisaligned s j ∨ HugeAbove i s j ∨ HugeTooLong i s j ∨ MmapHugeFits i s j ∨
    HugeShort i s j ∨ HugeEmpty i s j ∨ MmapFreeFits i s j ∨ MmapPageFree s j := by
  by_cases bad : MmapBad s j
  · exact .inl bad
  obtain ⟨L0,anon⟩ := not_or.mp bad
  refine .inr ?_
  by_cases fx : fixedOf (s j).cpu.GPR[10] = 0
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ?_)))))))
    by_cases big : (0x1fffff#64 : Addr).toNat < (regRsi (s j).cpu).toNat
    · have fb : MmapFreeBig s j := ⟨L0,anon,fx,big⟩
      by_cases sh : (bump (hugeBytes i)).toNat < (regRsi (s j).cpu).toNat
      · exact .inl ⟨fb,sh⟩
      by_cases em : (bump (hugeBytes i) + 0x200000000#64).toNat ≤ (0x200000000#64 : Addr).toNat
      · exact .inr (.inl ⟨fb,sh,em⟩)
      · exact .inr (.inr (.inl ⟨fb,sh,em⟩))
    · exact .inr (.inr (.inr ⟨L0,anon,fx,big⟩))
  by_cases lo : regRdi (s j).cpu >>> 33 = 0
  · have fl : MmapFixedLow s j := ⟨L0,anon,fx,lo⟩
    by_cases al : regRdi (s j).cpu <<< 52 = 0
    · by_cases out : (0xfffffffefc110000#64 + regRdi (s j).cpu).toNat < 0xfffffffffe110000
      · exact .inr (.inl ⟨fl,al,out⟩)
      by_cases tl : (0x102000000#64 - regRdi (s j).cpu + 0x1ef0000#64).toNat < (regRsi (s j).cpu).toNat
      · exact .inr (.inr (.inl ⟨fl,al,out,tl⟩))
      · exact .inr (.inr (.inr (.inl ⟨fl,al,out,tl,fixedFitsOf _ _ lo L0 al out tl⟩)))
    · exact .inl ⟨fl,al⟩
  · have hf : MmapHighFixed s j := ⟨L0,anon,fx,lo⟩
    refine .inr (.inr (.inr (.inr ?_)))
    by_cases al : regRdi (s j).cpu <<< 43 = 0
    · by_cases ab : (bump (hugeBytes i) + 0x200000000#64).toNat ≤ (regRdi (s j).cpu).toNat
      · exact .inr (.inl ⟨hf,al,ab⟩)
      by_cases tl : (bump (hugeBytes i) + 0x200000000#64 - regRdi (s j).cpu).toNat < (regRsi (s j).cpu).toNat
      · exact .inr (.inr (.inl ⟨hf,al,ab,tl⟩))
      · exact .inr (.inr (.inr (.inl ⟨hf,al,ab,tl,hugeFitsOf i _ _ lo L0 al ab tl⟩)))
    · exact .inl ⟨hf,al⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
