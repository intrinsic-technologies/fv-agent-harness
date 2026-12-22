import Harness.Proofs.CopyPages
import Harness.Proofs.HugeMath
import Harness.Proofs.HybridProbe

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
open Pipes
variable {r : KernelRun} {k l n i : Nat} {root buf sp ret va e : Word}
variable {who : Fin 16} {mem mem' : Ram} {live : Present}

theorem ramReadU64_eq_memLoad (m : Ram) (a : Word) :
    ramReadU64 m a = memLoad m a 64 := by
  have dword (x : Word) : BitVec.ofNat 32 (ramReadU32 m x).toNat = memLoad m x 32 := by
    have eq (v : UInt32) : BitVec.ofNat 32 v.toNat = v.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat,UInt32.toNat_toBitVec,Nat.mod_eq_of_lt (show v.toNat < 2^32 from v.toBitVec.isLt)]
    rw [eq]
    unfold memLoad ramReadU32
    rw [show 32 / 8 = 4 from rfl,show List.range 4 = [0,1,2,3] from rfl]
    simp only [List.foldl_cons,List.foldl_nil,BitVec.add_zero,show 8*0=0 by rfl,BitVec.shiftLeft_zero,
      show ∀ y : BitVec 32, 0 ||| y = y from fun y => BitVec.zero_or]
    change (ramReadByte m x).toUInt32.toBitVec |||
      ((ramReadByte m (x+1)).toUInt32.toBitVec <<< 8) |||
      ((ramReadByte m (x+2)).toUInt32.toBitVec <<< 16) |||
      ((ramReadByte m (x+3)).toUInt32.toBitVec <<< 24) = _
    have hu (b : UInt8) : b.toUInt32.toBitVec = BitVec.ofNat 32 b.toNat := by
      apply BitVec.eq_of_toNat_eq
      have bd : b.toNat < 256 := b.toBitVec.isLt
      rw [UInt32.toNat_toBitVec,UInt8.toNat_toUInt32,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rw [hu,hu,hu,hu]
    rfl
  have hi : (memLoad m a 64).extractLsb' 32 32 = memLoad m (a+4) 32 :=
    Refine.extractLsb'_memLoad m a 32 32 (by decide) (by decide) (by decide)
  rw [ramReadU64,dword,dword,low32 m a,←hi]
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  by_cases lo : i < 32
  · simp [lo,bound]
  · have le : 32 ≤ i := Nat.le_of_not_lt lo
    have lt : i - 32 < 32 := by omega
    simp [lo,le,bound,lt,show 32 + (i-32) = i by omega]

theorem leafTop (va : Word) :
    va >>> 26 = 64 ↔ Hybrid.baseWindow va.toNat := by
  rw [←BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  change va.toNat / 2^26 = 64 ↔ 2^32 ≤ va.toNat ∧ va.toNat < 2^32 + 2^26
  omega

theorem baseEntry (hb : Hybrid.baseWindow va.toNat) :
    ptBase who + (((0xffffffff00000000 + va) >>> 12) <<< 3) + 0#64 =
      Hybrid.entryAddr who va.toNat := by
  have inRange : IsMapped (fun _ => true) va.toNat := ⟨hb.1,hb.2,rfl⟩
  rw [Hybrid.entryAddr,ite_eq_left hb,BitVec.add_zero,pteOffset inRange,Nat.mul_comm (page va.toNat)]
  rfl

theorem hugeEntry (hh : hugeVa who va.toNat) :
    c6iMetalLayout.slotPml4 who + 0x23000 +
      (num (VmClock.hugeIndex va) <<< 3) + 0#64 = Hybrid.entryAddr who va.toNat := by
  rw [BitVec.add_zero,← VmClock.hugePdeEq hh,VmClock.hugePde]
  apply congrArg (c6iMetalLayout.slotPml4 who + (0x23000 : Word) + ·)
  apply BitVec.eq_of_toNat_eq
  have bd : VmClock.hugeIndex va < 16384 :=
    Nat.lt_of_lt_of_le (Hybrid.huge_index.mp hh).2 (Hybrid.hugePages_le who)
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,wordNat (by omega),BitVec.toNat_ofNat]
  omega

theorem hugePtLow (who : Fin 16) : (c6iMetalLayout.slotPml4 who + 0x23000) >>> 32 = 0 := by
  revert who
  decide +kernel

theorem entryMove (hw : Hybrid.window who va.toNat) (high : High mem' mem) :
    ramReadU64 mem' (Hybrid.entryAddr who va.toNat) =
      ramReadU64 mem (Hybrid.entryAddr who va.toNat) ∧
    (Backed mem (Hybrid.entryAddr who va.toNat) 8 →
      Backed mem' (Hybrid.entryAddr who va.toNat) 8) := by
  obtain ⟨lo,hi⟩ := Hybrid.entryAddr_bounds hw
  have eq (j : Nat) (lt : j < 8) :
      mem'[Hybrid.entryAddr who va.toNat + BitVec.ofNat 64 j]? =
      mem[Hybrid.entryAddr who va.toNat + BitVec.ofNat 64 j]? :=
    high _ (.inl (by rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega))
  constructor
  · rw [ramReadU64_eq_memLoad,ramReadU64_eq_memLoad]
    apply memLoad_congr
    intro j lt
    simp only [memByte, PhysicalMemory.read]
    rw [eq j lt]
  · exact fun b => ⟨b.lo,b.hi,fun j lt => by rw [eq j lt]; exact b.live j lt⟩

theorem maskByte (e : Word) (m : BitVec 8) :
    ((~~~(e.setWidth 32)).setWidth 64).setWidth 8 &&& m = 0 ↔
      e &&& m.setWidth 64 = m.setWidth 64 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    by_cases low : j < 8
    · have z := congrArg (fun v : BitVec 8 => v.getLsbD j) h
      simp only [BitVec.getLsbD_and,BitVec.getLsbD_setWidth,BitVec.getLsbD_not,
        hj,low,show j < 32 by omega,decide_true,Bool.true_and] at z ⊢
      rw [show (0 : BitVec 8).getLsbD j = false by simp] at z
      change (!e.getLsbD j && m.getLsbD j) = false at z
      generalize e.getLsbD j = a, m.getLsbD j = b at z ⊢
      cases a <;> cases b <;> first | rfl | contradiction
    · simp [BitVec.getLsbD_of_ge m j (by omega)]
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have z := congrArg (fun v : Word => v.getLsbD j) h
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_setWidth,BitVec.getLsbD_not,
      hj,show j < 32 by omega,show j < 64 by omega,decide_true,Bool.true_and] at z ⊢
    rw [show (0 : BitVec 8).getLsbD j = false by simp]
    change (!e.getLsbD j && m.getLsbD j) = false
    generalize e.getLsbD j = a, m.getLsbD j = b at z ⊢
    cases a <;> cases b <;> first | rfl | contradiction

theorem smallPerm (hb : Hybrid.baseWindow va.toNat) (e : Word) :
    ((~~~(e.setWidth 32)).setWidth 64).setWidth 8 &&& 5 = 0 ↔ Hybrid.permitted va.toNat e := by
  rw [maskByte]
  simp only [Hybrid.permitted,Hybrid.user,hb,not_true_eq_false,false_implies,
    and_true,beq_iff_eq]
  rfl

theorem hugePerm (hh : hugeVa who va.toNat) (e : Word) :
    ((~~~(e.setWidth 32)).setWidth 64).setWidth 8 &&& 0x85 = 0 ↔ Hybrid.permitted va.toNat e := by
  rw [maskByte]
  change e &&& Hybrid.need true false = Hybrid.need true false ↔ _
  rw [Hybrid.need_iff]
  simp [Hybrid.permitted,Hybrid.huge_not_base hh]

theorem hugeAlign (e : Word) :
    e.setWidth 32 &&& 0x1ff000 = 0 ↔ (cr3PhysAddr e).toNat % hugePageSize = 0 := by
  rw [←BitVec.toNat_inj,BitVec.toNat_and,BitVec.toNat_setWidth,Hybrid.frameNat,
    maskNat _ _ 9 (by decide) (by decide)]
  change e.toNat % 2^32 / 2^12 % 2^9 * 2^12 = 0 ↔
    e.toNat / 4096 % 2^40 * 4096 % 2097152 = 0
  omega

theorem joinBits (a b : Word) (bits : Nat) (lo : a.toNat % 2^bits = 0) (hi : b.toNat < 2^bits)
    (bd : a.toNat + b.toNat < 2^64) : a ||| b = a + b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or,BitVec.toNat_add,Nat.mod_eq_of_lt bd]
  have h := Nat.or_div_two_pow (a := a.toNat) (b := b.toNat) (n := bits)
  have l := Nat.or_mod_two_pow (a := a.toNat) (b := b.toNat) (n := bits)
  rw [Nat.div_eq_of_lt hi,Nat.or_zero] at h
  rw [lo,Nat.zero_or,Nat.mod_eq_of_lt hi] at l
  have h1 := Nat.mod_add_div (a.toNat ||| b.toNat) (2^bits)
  have h2 := Nat.mod_add_div a.toNat (2^bits)
  rw [h,l] at h1
  rw [lo] at h2
  omega

theorem smallOffset (hb : Hybrid.baseWindow va.toNat) (e : Word) :
    (va.setWidth 32 &&& 0xfff).setWidth 64 ||| cr3PhysAddr e =
      cr3PhysAddr e + num (Hybrid.offset va.toNat) := by
  rw [BitVec.or_comm,offsetBits,Hybrid.offset,ite_eq_left hb]
  apply joinBits _ _ 12
  · rw [Hybrid.frameNat]; omega
  · rw [wordNat (by omega)]; omega
  · rw [Hybrid.frameNat,wordNat (by omega)]; omega

theorem hugeOffset (hh : hugeVa who va.toNat) (ha : (cr3PhysAddr e).toNat % hugePageSize = 0) :
    cr3PhysAddr e ||| (va.setWidth 32 &&& 0x1fffff).setWidth 64 =
      cr3PhysAddr e + num (Hybrid.offset va.toNat) := by
  have eq : (va.setWidth 32 &&& 0x1fffff).setWidth 64 = num (va.toNat % hugePageSize) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_and,BitVec.toNat_setWidth]
    change (va.toNat % 2^32 &&& (2^21-1)) % 2^64 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    unfold hugePageSize
    rw [wordNat (by omega)]
    omega
  rw [eq,Hybrid.offset,ite_eq_right (Hybrid.huge_not_base hh)]
  unfold hugePageSize at *
  apply joinBits _ _ 21 ha
  · rw [wordNat (by omega)]; omega
  · rw [Hybrid.frameNat,wordNat (by omega)]; omega

theorem slotLast (who : Fin 16) :
    (num (c6iMetalLayout.slotSize who) + c6iMetalLayout.slotBase who).toNat =
      (c6iMetalLayout.slotBase who).toNat + c6iMetalLayout.slotSize who := by
  revert who
  decide +kernel

theorem slotFirst (who : Fin 16) :
    (c6iMetalLayout.slotBase who + 0x4000000).toNat =
      (c6iMetalLayout.slotBase who).toNat + userWindowSize := by
  revert who
  decide +kernel

theorem hugeEnd (e : Word) :
    (cr3PhysAddr e + 0x200000).toNat = (cr3PhysAddr e).toNat + hugePageSize := by
  rw [BitVec.toNat_add,Hybrid.frameNat]
  change (_ + 2097152) % 2^64 = _ + 2097152
  omega

theorem mappedBase (h : IsMapped live va.toNat) : Hybrid.baseWindow va.toNat :=
  (leafTop _).mp (topBits h)

theorem mappedEntry (who : Fin 16) (h : IsMapped live va.toNat) :
    Hybrid.entryAddr who va.toNat = pte (homeOf who) (page va.toNat) := by
  rw [←baseEntry (mappedBase h),BitVec.add_zero,pteOffset h,ptAddress]

theorem mappedLeaf (h : IsMapped live va.toNat) (s : Sparse (homeOf who) live mem) :
    Hybrid.translate_leaf mem who va.toNat = some (userAt (homeOf who) va) := by
  rw [Hybrid.translate_leaf_iff]
  dsimp only
  have hb := mappedBase h
  rw [ramReadU64_eq_memLoad,mappedEntry who h,leafValue h s]
  have eq : cr3PhysAddr (value (homeOf who) (page va.toNat)) = atPage (homeOf who) va.toNat :=
    maskedValue _ (pageBound h)
  refine ⟨.inl hb,(smallPerm hb _).mp (pagePermByte _ _ (.inl rfl)),?_,?_⟩
  · rw [Hybrid.frameOK,ite_eq_left hb]
    have b := bounds who h
    rw [BitVec.add_comm,slotLast] at b
    rw [eq]
    exact b
  · change _ = _ + num (Hybrid.offset va.toNat)
    rw [←smallOffset hb,offsetBits,BitVec.or_comm,eq]
    exact (insertOffset _ h).symm

end Transfer
end JobChannel.HTTPS.Agent.Low
