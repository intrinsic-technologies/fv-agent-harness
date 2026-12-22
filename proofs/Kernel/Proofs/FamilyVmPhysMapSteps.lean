import Kernel.Proofs.FamilyVmPhysMapTrack
import Kernel.Proofs.FamilyVmMapLoggedPhys

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserMap
open Kernel.Proofs.Direct.HighCopy (ZeroLoop ZeroPost zero_log high_stable HugeLoop HugePost kva)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {K : Addr → Prop} {n : Nat} {x : View} {Q : View → Prop}

theorem FTrackLS.ofMapJournal (h : Kernel.Proofs.Registry.PC.MapJournal.Cert n x Q) :
    FTrackLS w C D J physKeep n x Q := by
  induction h with
  | done q => exact .done q
  | issue site ip g av _ ih =>
    refine .issue site.1.original.site site.1.skip site.2 site.1.original.stable ip g ?_ ih
    rintro q p v mem (k | mac | flag)
    · exact (av q).2 p v mem k
    · exact ((av q).1 p v mem).1 mac
    · exact ((av q).1 p v mem).2 flag

theorem frameNotService (s : Fin 16) (va : Addr) (hd : (dir va).val < 32) (ne : s ≠ 0)
    (k : Nat) (hk : k < 4096) : ¬ ForkTame.ServiceByte (frameBase s va + bump k) := by
  obtain ⟨_,⟨_,lo,hi⟩,_⟩ := SlotMap.base4K_geometry s hd (idx va)
  exact slotNotService ne (Kernel.Proofs.Direct.HighCert.slotByte lo hi hk)

theorem hugeNotService (s : Fin 16) {j : Nat} {k : Fin 512}
    (fit : SlotMap.offset2M j k + hugePageSize ≤ hugeBytes s) (ne : s ≠ 0) (t : Nat)
    (ht : t < hugePageSize) : ¬ ForkTame.ServiceByte (SlotMap.base2M s j k + bump t) := by
  obtain ⟨_,⟨_,lo,stop⟩,_⟩ := SlotMap.base2M_geometry s fit
  exact slotNotService ne
    (Kernel.Proofs.Direct.HighCert.slotByte (Nat.le_trans (Nat.le_add_right _ _) lo) stop ht)

section generalM
variable (lift : ∀ {n : Nat} {x : View} {Q : View → Prop},
    Kernel.Proofs.Registry.PC.MapJournal.Cert n x Q → FTrackLS w C D J K n x Q)
  (high : ∀ p : Addr, 2^32 ≤ p.toNat → ¬ K p)
include lift high

theorem FTrackLS.zeroCycleKS {s ret dst d : Addr} {x y : View} {i : Nat}
    (h : Kernel.Proofs.Direct.SlotModel.HighCopy.ZeroCaller s ret dst d x)
    (dest : Kernel.Proofs.Direct.HighCert.OffKey w d 4096)
    (destOff : C → ∀ k, k < 4096 → ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (slotOff : C → ∀ k, k < 4096 → ¬ ForkTame.ServiceByte (d + bump k))
    (log : ∀ k, k < 4096 → J (d + bump k) 0)
    (hi : i < 512) (loop : ZeroLoop x s dst d i y) :
    FTrackLS w C D J K 4 y (ZeroLoop x s dst d (i+1)) := by
  have pc : y.pc = 0x206f70 := loop.pc.trans (by simp [ZeroPage.next,Nat.ne_of_lt hi])
  have area : Store x.ram dst d 4096 := ⟨.inl h.high,h.present⟩
  have stable := high_stable (D := D) (h.high.sub (8*i) 8 (by omega))
  apply FTrackLS.atPc pc
  refine FTrackLS.memory (ip206f70 (ZeroPage.offset d i) stable)
    (Form.storeImm_public _ _ _ (dest.sub (8*i) 8 (by omega)))
    (fun hc _ => Kernel.Proofs.Direct.SlotModel.SlotModel.SysTransition.storeImm_private _ _ _ _ _
      fun j hj => by
        rw [Kernel.Proofs.Direct.HighCert.zoffset_add]
        exact destOff hc (8*i+j) (by omega))
    (fun hc y => storeImmSlot _ _ _ _ y fun j hj => by
      rw [Kernel.Proofs.Direct.HighCert.zoffset_add]
      exact slotOff hc (8*i+j) (by omega))
    (fun hc _ q v mem => by
      obtain ⟨k,hk,rfl,rfl⟩ := zero_log (d := d) hi mem
      exact slotOff hc k hk)
    (by decide +kernel) (by decide) (fun _ => rfl) rfl ?_ ?_ ?_ fun _ => ?_
  · direct_regs [Form.storeImm,loop.ptr,loop.index,scaled]
    exact (area.keep loop.keep).sub (8*i) 8 (by omega)
  · intro _ p v mem _
    obtain ⟨k,hk,rfl,rfl⟩ := zero_log (d := d) hi mem
    exact log k hk
  · intro _ p v mem
    obtain ⟨k,hk,rfl,rfl⟩ := zero_log (d := d) hi mem
    have top := h.high.hi
    have bot := h.high.lo
    have e : (d + bump k).toNat = d.toNat + k := addr_sum _ _ (by omega)
    exact high _ (by omega)
  · exact lift (Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.HighCopy.zero_tail h hi loop)

theorem FTrackLS.kzeroPageKS {s ret dst d : Addr} {x : View}
    (h : Kernel.Proofs.Direct.SlotModel.HighCopy.ZeroCaller s ret dst d x)
    (dest : Kernel.Proofs.Direct.HighCert.OffKey w d 4096)
    (destOff : C → ∀ k, k < 4096 → ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (slotOff : C → ∀ k, k < 4096 → ¬ ForkTame.ServiceByte (d + bump k))
    (log : ∀ k, k < 4096 → J (d + bump k) 0)
    (stackS : Inside SlotModel.Workspace s 8) (lo : 0x1220000 ≤ s.toNat) :
    FTrackLS w C D J K 2060 x (ZeroPost s ret dst d x) :=
  (lift (Kernel.Proofs.Registry.PC.MapJournal.startZero h stackS lo)).bind (k := 2050) fun _ start =>
    (FTrackLS.iterate (ZeroLoop x s dst d)
      (fun hi => FTrackLS.zeroCycleKS lift high h dest destOff slotOff log hi) 512 rfl start).bind (k := 2)
      fun _ done =>
        lift (Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.HighCopy.zero_restore h done)

end generalM

section mapM
variable {s : Fin 16} {va sp ret : Addr} {y : View}
variable (lift : ∀ {n : Nat} {x : View} {Q : View → Prop},
    Kernel.Proofs.Registry.PC.MapJournal.Cert n x Q → FTrackLS w (s ≠ 0) D J K n x Q)
  (high : ∀ p : Addr, 2^32 ≤ p.toNat → ¬ K p)
include lift high

theorem FTrackLS.zeroMapFrameKS (hw : valid w)
    (h : MapCaller s va sp ret x) (c : PageCall s va sp x y)
    (log : ∀ j, j < 4096 → J (frameBase s va + bump j) 0) :
    FTrackLS w (s ≠ 0) D J K 2061 y (PageZero s va sp x) := by
  have stack : Inside Kernel.Proofs.Direct.Workspace (bottom sp) 16 := by
    simpa using h.area.sub 0 16 (by decide)
  have stackS : Inside SlotModel.Workspace (bottom sp) 16 := by
    simpa using (SlotModel.UserMap.MapArgs.area h.toMapArgs).sub 0 16 (by decide)
  have room := h.room
  have lo8 : 0x1220000 ≤ (bottom sp + 8#64).toNat := by
    simp only [bottom]
    bv_omega
  have lo0 : 0x1220000 ≤ (bottom sp).toNat := by
    simp only [bottom]
    bv_omega
  have back : UserRun.SlotBacked y.ram s := c.mem.symm ▸ h.saved_back
  have call := Kernel.Proofs.Registry.PC.MapJournal.smallCallZero c.pc c.rsp stackS stack lo8 back
    h.small.dir_lt (idx va) c.arg
  refine (lift call).bind (k := 2060) fun _ enter => ?_
  have off := (Kernel.Proofs.Direct.HighCert.safeSmall hw s h.small.dir_lt (idx va)).offKey
  have z := enter.entry
  exact (FTrackLS.kzeroPageKS lift high ⟨z.pc,z.sp,z.arg,z.high,z.present,stackS,z.target,z.fetch⟩ off
    (fun ne => Kernel.Proofs.Direct.HighCert.frameOff s va h.small.dir_lt ne)
    (fun ne => frameNotService s va h.small.dir_lt ne) log
    (by simpa using stackS.sub 0 8 (by decide)) lo0).weaken
    fun _ z => c.zeroed h (enter.finish c.rsp z)

theorem FTrackLS.mapPageKS (hw : valid w) (h : MapCaller s va sp ret x)
    (log : memLoad x.ram (pte s va) 64 = 0 → ∀ j, j < 4096 → J (frameBase s va + bump j) 0) :
    FTrackLS w (s ≠ 0) D J K (mapCost x.ram s va) x (MapPost s va sp ret x) := by
  unfold mapCost
  refine (lift
    (Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserMap.page_to_branch h)).bind fun _ a => ?_
  split
  · rename_i hole
    refine (lift
      (Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserMap.prepare_zero h a hole)).bind
        (k := 2071) fun _ c => ?_
    exact (FTrackLS.zeroMapFrameKS lift high hw h c (log hole)).bind (k := 10) fun _ z =>
      lift (Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserMap.after_zero h z hole)
  · exact lift (Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserMap.map_existing h a ‹_›)

end mapM

section generalM
variable (lift : ∀ {n : Nat} {x : View} {Q : View → Prop},
    Kernel.Proofs.Registry.PC.MapJournal.Cert n x Q → FTrackLS w C D J K n x Q)
  (high : ∀ p : Addr, 2^32 ≤ p.toNat → ¬ K p)
include lift high

theorem FTrackLS.hugeStepKS {u : Fin 16} {j : Nat} {k : Fin 512} {y : View} {i : Nat}
    (hw : valid w) (back : UserRun.SlotBacked x.ram u)
    (fit : SlotMap.offset2M j k + hugePageSize ≤ hugeBytes u)
    (destOff : C → ∀ t, t < hugePageSize →
      ¬ Kernel.Spec.PageTable.privatePage.contains (SlotMap.base2M u j k + bump t))
    (slotOff : C → ∀ t, t < hugePageSize → ¬ ForkTame.ServiceByte (SlotMap.base2M u j k + bump t))
    (log : ∀ t, t < hugePageSize → J (SlotMap.base2M u j k + bump t) 0)
    (hi : i < 512) (h : HugeLoop 0x123fe70#64 (SlotMap.base2M u j k) x i y) :
    FTrackLS w C D J K 2066 y (HugeLoop 0x123fe70#64 (SlotMap.base2M u j k) x (i+1)) := by
  have hb : BusMemory.High (kva (SlotMap.base2M u j k)) (SlotMap.base2M u j k) hugePageSize := by
    obtain ⟨_,⟨_,lo,stop⟩,_⟩ := SlotMap.base2M_geometry u fit
    exact Kernel.Proofs.Direct.HighCopy.slot u (Nat.le_trans (Nat.le_add_right _ _) lo) stop
  refine (lift (Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.HighCopy.huge_args hi h)).bind
    (k := 2064) fun z a => ?_
  have sp := (a.regs 4 (by decide) (by decide)).trans h.sp
  have now : UserRun.SlotBacked z.ram u := by
    rw [a.ram]
    exact fun q hq => h.keep _ (back q hq)
  have chunk : 4096*i + 4096 ≤ hugePageSize := by unfold hugePageSize; omega
  have call := Kernel.Proofs.Registry.PC.MapJournal.hugeCallZero a.pc sp hugeStackS hugeStackD
    (by decide) now fit hi a.arg
  refine ((lift call).bind (k := 2060) fun _ enter => ?_).bind (k := 3) fun _ post =>
    lift (Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.HighCopy.huge_tail hb hugeStackS hi h a
      post)
  have off := ((Kernel.Proofs.Direct.HighCert.safeHuge hw u fit).sub _ _ chunk).offKey
  have ze := enter.entry
  exact (FTrackLS.kzeroPageKS lift high ⟨ze.pc,ze.sp,ze.arg,ze.high,ze.present,hugeStackS,ze.target,
      ze.fetch⟩ off
    (fun hc t ht => by
      rw [BitVec.add_assoc,bump_add]
      exact destOff hc _ (by omega))
    (fun hc t ht => by
      rw [BitVec.add_assoc,bump_add]
      exact slotOff hc _ (by omega))
    (fun t ht => by
      rw [BitVec.add_assoc,bump_add]
      exact log _ (by omega))
    (by simpa using hugeStackS.sub 0 8 (by decide)) (by decide)).weaken
    fun _ zp => enter.finish sp zp

theorem FTrackLS.zeroHugeKS {u : Fin 16} {j : Nat} {k : Fin 512} (hw : valid w)
    (ip : x.pc = 0x207a20) (sp : x.regs[4] = 0x123fe70#64 + 16)
    (back : UserRun.SlotBacked x.ram u)
    (fit : SlotMap.offset2M j k + hugePageSize ≤ hugeBytes u)
    (base : x.regs[12] = SlotMap.base2M u j k) (count : x.regs[13] = 0xfffffffffffff000)
    (destOff : C → ∀ t, t < hugePageSize →
      ¬ Kernel.Spec.PageTable.privatePage.contains (SlotMap.base2M u j k + bump t))
    (slotOff : C → ∀ t, t < hugePageSize → ¬ ForkTame.ServiceByte (SlotMap.base2M u j k + bump t))
    (log : ∀ t, t < hugePageSize → J (SlotMap.base2M u j k + bump t) 0) :
    FTrackLS w C D J K (2066*512) x (HugePost 0x123fe70#64 u (SlotMap.base2M u j k) x) := by
  have init : HugeLoop 0x123fe70#64 (SlotMap.base2M u j k) x 0 x :=
    ⟨ip,base,sp,count,KeepsRegs.refl _ _,fun _ hi => by omega,Frame.refl _,fun _ => id⟩
  refine (FTrackLS.iterate (HugeLoop 0x123fe70#64 (SlotMap.base2M u j k) x)
    (fun hi h => FTrackLS.hugeStepKS lift high hw back fit destOff slotOff log hi h) 512 rfl init).weaken
    fun y h => ?_
  exact ⟨h.pc,h.base,h.sp,h.count,h.regs,h.cleared,h.frame,fun p hp => h.keep _ (back p hp),h.keep⟩

end generalM

section mapM
open Kernel.Proofs.Direct.SlotModel.UserImage
open Kernel.Proofs.Direct.UserAlloc (cursor2M)
open Kernel.Proofs.Direct.UserImage (hugePages)
variable {s : Fin 16} {i : Nat} {ret : Addr}
variable (lift : ∀ {n : Nat} {x : View} {Q : View → Prop},
    Kernel.Proofs.Registry.PC.MapJournal.Cert n x Q → FTrackLS w (s ≠ 0) D J K n x Q)
  (high : ∀ p : Addr, 2^32 ≤ p.toNat → ¬ K p)
include lift high

theorem FTrackLS.mapHugeKS (hw : valid w) (h : MappedCall s ret x) (ip : x.pc = 0x207930)
    (va : x.regs[6] = cursor2M i) (hi : i < hugePages s)
    (image : UserState.Image x.ram) (back : UserRun.SlotBacked x.ram s)
    (log : UserAlloc.emptyAt x.ram s 35 i = true →
      ∀ t, t < hugePageSize → J (hugeBase s i + bump t) 0) :
    FTrackLS w (s ≠ 0) D J K (mapHugeCost s i x.ram) x (HugeMapped s i ret x) := by
  have start := lift (Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserImage.huge_lookup
    h ip va hi)
  by_cases hole : UserAlloc.emptyAt x.ram s 35 i = true
  · refine FTrackLS.recast (by simp only [mapHugeCost,hole,↓reduceIte] <;> omega)
      (start.bind (k := 6 + (2066*512 + 12)) fun y a => (lift
        (Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserImage.HugeTested.prepare a h
          hole)).bind (k := 2066*512 + 12) fun z c => ?_)
    have fit := (Kernel.Proofs.Direct.UserImage.large_fit s i).mpr hi
    have present : UserRun.SlotBacked z.ram s := by
      rw [c.mem]
      apply back.frame
      apply (hugeSaved_frame x).mono
      intro p hp
      have := UserState.slot_high (s := s) hp
      unfold Window
      omega
    exact (FTrackLS.zeroHugeKS lift high hw c.pc (c.sp.trans (by decide)) present fit c.base c.count
      (fun ne t ht => hugeOff s fit ne t ht) (fun ne t ht => hugeNotService s fit ne t ht) (log hole)).bind fun _ b =>
      (lift (Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserImage.HugeZeroCall.publish c h hi
        image hole b)).weaken fun _ post =>
        ⟨post,post.toHugeEffects.fresh_values hi image hole,fun no => False.elim (no hole)⟩
  · refine FTrackLS.recast (by simp only [mapHugeCost,hole,↓reduceIte,Bool.false_eq_true])
      (start.bind fun _ a => lift
        (Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserImage.HugeTested.hit_exact a h hi image
          back hole))

end mapM

theorem FTrackLS.mapPagePhys {s : Fin 16} {va sp ret : Addr} (hw : valid w)
    (h : MapCaller s va sp ret x)
    (log : memLoad x.ram (pte s va) 64 = 0 → ∀ j, j < 4096 → J (frameBase s va + bump j) 0) :
    FTrackLS w (s ≠ 0) D J physKeep (mapCost x.ram s va) x (MapPost s va sp ret x) :=
  FTrackLS.mapPageKS (fun c => FTrackLS.ofMapJournal c) (fun _ hp => physKeep_high hp) hw h log

theorem FTrackLS.mapHugePhys {s : Fin 16} {i : Nat} {ret : Addr} (hw : valid w)
    (h : Kernel.Proofs.Direct.SlotModel.UserImage.MappedCall s ret x) (ip : x.pc = 0x207930)
    (va : x.regs[6] = Kernel.Proofs.Direct.UserAlloc.cursor2M i)
    (hi : i < Kernel.Proofs.Direct.UserImage.hugePages s)
    (image : UserState.Image x.ram) (back : UserRun.SlotBacked x.ram s)
    (log : UserAlloc.emptyAt x.ram s 35 i = true →
      ∀ t, t < hugePageSize → J (Kernel.Proofs.Direct.SlotModel.UserImage.hugeBase s i + bump t) 0) :
    FTrackLS w (s ≠ 0) D J physKeep (Kernel.Proofs.Direct.SlotModel.UserImage.mapHugeCost s i x.ram) x
      (Kernel.Proofs.Direct.SlotModel.UserImage.HugeMapped s i ret x) :=
  FTrackLS.mapHugeKS (fun c => FTrackLS.ofMapJournal c) (fun _ hp => physKeep_high hp) hw h ip va hi
    image back log

end Kernel.Proofs.Direct.SlotModel.HighCert
