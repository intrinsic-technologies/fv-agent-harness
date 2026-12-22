import Kernel.Proofs.FamilyVmMapLoggedLeaf
import Kernel.Proofs.AssemblyLeafZero
import Kernel.Proofs.FamilyVmMapLoggedPlan

namespace Kernel.Proofs.Registry.PC.MapJournal
leaf_journal_at Kernel.Proofs.Registry.PC.MapJournal Kernel.Proofs.Registry.PC.Journal.hugeCallZero
end Kernel.Proofs.Registry.PC.MapJournal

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

def physKeep (p : Addr) : Prop :=
  Kernel.Proofs.Registry.PC.MapJournal.kept p ∨ Window 0x62a9c6 6 p ∨ Window 0x62a9d8 4 p

theorem physKeep_low {p : Addr} (h : physKeep p) : p.toNat < 0x1220000 := by
  rcases h with ((k|e)|f)|mac|flag
  · rcases k with role | files
    · have := Kernel.Proofs.Registry.role_below role
      omega
    · have := Kernel.Proofs.Registry.file_bounds files
      omega
  · rcases Kernel.Proofs.Registry.PC.MapJournal.extra_bounds (.inl e) with h|h|⟨i,h⟩|h|h|h
    all_goals (try have := i.isLt)
    all_goals omega
  · unfold Window at f
    omega
  · unfold Window at mac
    omega
  · unfold Window at flag
    omega

theorem physKeep_tight {p : Addr} (h : physKeep p) : p.toNat < 0x62aa00 := by
  rcases h with ((k|e)|f)|mac|flag
  · rcases k with role | files
    · have := Kernel.Proofs.Registry.role_below role
      omega
    · have := Kernel.Proofs.Registry.file_bounds files
      omega
  · rcases Kernel.Proofs.Registry.PC.MapJournal.extra_bounds (.inl e) with h|h|⟨i,h⟩|h|h|h
    all_goals (try have := i.isLt)
    all_goals omega
  · unfold Window at f
    omega
  · unfold Window at mac
    omega
  · unfold Window at flag
    omega

theorem physKeep_nmi {p : Addr} (h : physKeep p) : ¬ NmiFrameBytes awsInterruptProfile p := by
  intro nmi
  rw [InterruptFrame.inside] at nmi
  have := physKeep_tight h
  omega

theorem physKeep_park {p : Addr} (h : SysTransition.ParkKeep p) : physKeep p := by
  rcases h with ⟨j,rfl⟩ | mac | flag | role | ⟨r,pipe⟩
  · have hj := SysTransition.filter_nat j
    have hb := j.isLt
    exact .inl (.inr (by unfold Window; omega))
  · exact .inr (.inl mac)
  · exact .inr (.inr flag)
  · exact .inl (.inl (.inl (.inl role)))
  · have := SysTransition.pipe_nat r
    unfold BootRow Window at pipe
    exact .inl (.inl (.inl (.inr (.inr ⟨by omega,by omega⟩))))

theorem physKeep_high {p : Addr} (h : 2^32 ≤ p.toNat) : ¬ physKeep p :=
  fun k => by have := physKeep_low k; omega

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {K : Addr → Prop} {n : Nat} {x : View} {Q : View → Prop}

theorem FTrackL.ofMapJournal (h : Kernel.Proofs.Registry.PC.MapJournal.Cert n x Q) :
    FTrackL w C D J physKeep n x Q := by
  induction h with
  | done q => exact .done q
  | issue site ip g av _ ih =>
    refine .issue site.1.original.site site.1.skip site.1.original.stable ip g ?_ ih
    rintro q p v mem (k | mac | flag)
    · exact (av q).2 p v mem k
    · exact ((av q).1 p v mem).1 mac
    · exact ((av q).1 p v mem).2 flag

section generalM
variable (lift : ∀ {n : Nat} {x : View} {Q : View → Prop},
    Kernel.Proofs.Registry.PC.MapJournal.Cert n x Q → FTrackL w C D J K n x Q)
  (high : ∀ p : Addr, 2^32 ≤ p.toNat → ¬ K p)
include lift high

theorem FTrackL.zeroCycleKM {s ret dst d : Addr} {x y : View} {i : Nat}
    (h : Kernel.Proofs.Direct.SlotModel.HighCopy.ZeroCaller s ret dst d x)
    (dest : Kernel.Proofs.Direct.HighCert.OffKey w d 4096)
    (destOff : C → ∀ k, k < 4096 → ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (log : ∀ k, k < 4096 → J (d + bump k) 0)
    (hi : i < 512) (loop : ZeroLoop x s dst d i y) :
    FTrackL w C D J K 4 y (ZeroLoop x s dst d (i+1)) := by
  have pc : y.pc = 0x206f70 := loop.pc.trans (by simp [ZeroPage.next,Nat.ne_of_lt hi])
  have area : Store x.ram dst d 4096 := ⟨.inl h.high,h.present⟩
  have stable := high_stable (D := D) (h.high.sub (8*i) 8 (by omega))
  apply FTrackL.atPc pc
  refine FTrackL.memory (ip206f70 (ZeroPage.offset d i) stable)
    (Form.storeImm_public _ _ _ (dest.sub (8*i) 8 (by omega)))
    (fun hc _ => Kernel.Proofs.Direct.SlotModel.SlotModel.SysTransition.storeImm_private _ _ _ _ _
      fun j hj => by
        rw [Kernel.Proofs.Direct.HighCert.zoffset_add]
        exact destOff hc (8*i+j) (by omega))
    (by decide +kernel) (fun _ => rfl) rfl ?_ ?_ ?_ fun _ => ?_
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

theorem FTrackL.kzeroPageKM {s ret dst d : Addr} {x : View}
    (h : Kernel.Proofs.Direct.SlotModel.HighCopy.ZeroCaller s ret dst d x)
    (dest : Kernel.Proofs.Direct.HighCert.OffKey w d 4096)
    (destOff : C → ∀ k, k < 4096 → ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (log : ∀ k, k < 4096 → J (d + bump k) 0)
    (stackS : Inside SlotModel.Workspace s 8) (lo : 0x1220000 ≤ s.toNat) :
    FTrackL w C D J K 2060 x (ZeroPost s ret dst d x) :=
  (lift (Kernel.Proofs.Registry.PC.MapJournal.startZero h stackS lo)).bind (k := 2050) fun _ start =>
    (FTrackL.iterate (ZeroLoop x s dst d)
      (fun hi => FTrackL.zeroCycleKM lift high h dest destOff log hi) 512 rfl start).bind (k := 2)
      fun _ done =>
        lift (Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.HighCopy.zero_restore h done)

end generalM

section mapM
variable {s : Fin 16} {va sp ret : Addr} {y : View}
variable (lift : ∀ {n : Nat} {x : View} {Q : View → Prop},
    Kernel.Proofs.Registry.PC.MapJournal.Cert n x Q → FTrackL w (s ≠ 0) D J K n x Q)
  (high : ∀ p : Addr, 2^32 ≤ p.toNat → ¬ K p)
include lift high

theorem FTrackL.zeroMapFrameKM (hw : valid w)
    (h : MapCaller s va sp ret x) (c : PageCall s va sp x y)
    (log : ∀ j, j < 4096 → J (frameBase s va + bump j) 0) :
    FTrackL w (s ≠ 0) D J K 2061 y (PageZero s va sp x) := by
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
  exact (FTrackL.kzeroPageKM lift high ⟨z.pc,z.sp,z.arg,z.high,z.present,stackS,z.target,z.fetch⟩ off
    (fun ne => Kernel.Proofs.Direct.HighCert.frameOff s va h.small.dir_lt ne) log
    (by simpa using stackS.sub 0 8 (by decide)) lo0).weaken
    fun _ z => c.zeroed h (enter.finish c.rsp z)

theorem FTrackL.mapPageKM (hw : valid w) (h : MapCaller s va sp ret x)
    (log : memLoad x.ram (pte s va) 64 = 0 → ∀ j, j < 4096 → J (frameBase s va + bump j) 0) :
    FTrackL w (s ≠ 0) D J K (mapCost x.ram s va) x (MapPost s va sp ret x) := by
  unfold mapCost
  refine (lift
    (Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserMap.page_to_branch h)).bind fun _ a => ?_
  split
  · rename_i hole
    refine (lift
      (Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserMap.prepare_zero h a hole)).bind
        (k := 2071) fun _ c => ?_
    exact (FTrackL.zeroMapFrameKM lift high hw h c (log hole)).bind (k := 10) fun _ z =>
      lift (Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserMap.after_zero h z hole)
  · exact lift (Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserMap.map_existing h a ‹_›)

end mapM

theorem FTrackL.mapPagePhys {s : Fin 16} {va sp ret : Addr} (hw : valid w)
    (h : MapCaller s va sp ret x)
    (log : memLoad x.ram (pte s va) 64 = 0 → ∀ j, j < 4096 → J (frameBase s va + bump j) 0) :
    FTrackL w (s ≠ 0) D J physKeep (mapCost x.ram s va) x (MapPost s va sp ret x) :=
  FTrackL.mapPageKM (fun c => FTrackL.ofMapJournal c) (fun _ hp => physKeep_high hp) hw h log

end Kernel.Proofs.Direct.SlotModel.HighCert
