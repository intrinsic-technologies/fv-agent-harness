import Kernel.Proofs.ProcessOutExecMapTrack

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

section generalM
variable (lift : ∀ {n : Nat} {x : View} {Q : View → Prop},
    ProcessOutside.Exec.Page.Cert n x Q → FTrackExec w C D J K n x Q)
  (high : ∀ p : Addr, 2^32 ≤ p.toNat → ¬ K p)
include lift high

theorem FTrackExec.zeroCycleKS {s ret dst d : Addr} {x y : View} {i : Nat}
    (h : Kernel.Proofs.Direct.SlotModel.HighCopy.ZeroCaller s ret dst d x)
    (dest : Kernel.Proofs.Direct.HighCert.OffKey w d 4096)
    (destOff : C → ∀ k, k < 4096 → ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (slotOff : C → ∀ k, k < 4096 → ¬ ForkTame.ServiceByte (d + bump k))
    (log : ∀ k, k < 4096 → J (d + bump k) 0)
    (hi : i < 512) (loop : ZeroLoop x s dst d i y) :
    FTrackExec w C D J K 4 y (ZeroLoop x s dst d (i+1)) := by
  have pc : y.pc = 0x206f70 := loop.pc.trans (by simp [ZeroPage.next,Nat.ne_of_lt hi])
  have area : Store x.ram dst d 4096 := ⟨.inl h.high,h.present⟩
  have stable := high_stable (D := D) (h.high.sub (8*i) 8 (by omega))
  apply FTrackExec.atPc pc
  refine FTrackExec.memory (ip206f70 (ZeroPage.offset d i) stable)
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
    (by decide +kernel) (by unfold ProcessFiles.Before; decide) (fun _ => rfl) rfl ?_ ?_ ?_ fun _ => ?_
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
  · exact lift (Kernel.Proofs.ProcessOutExecMapReplay.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.HighCopy.zero_tail h hi loop)

theorem FTrackExec.kzeroPageKS {s ret dst d : Addr} {x : View}
    (h : Kernel.Proofs.Direct.SlotModel.HighCopy.ZeroCaller s ret dst d x)
    (dest : Kernel.Proofs.Direct.HighCert.OffKey w d 4096)
    (destOff : C → ∀ k, k < 4096 → ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (slotOff : C → ∀ k, k < 4096 → ¬ ForkTame.ServiceByte (d + bump k))
    (log : ∀ k, k < 4096 → J (d + bump k) 0)
    (stackS : Inside SlotModel.Workspace s 8) (lo : 0x1220000 ≤ s.toNat) :
    FTrackExec w C D J K 2060 x (ZeroPost s ret dst d x) :=
  (lift (Kernel.Proofs.ProcessOutExecMapReplay.Kernel.Proofs.Registry.PC.MapJournal.startZero h stackS lo)).bind (k := 2050) fun _ start =>
    (FTrackExec.iterate (ZeroLoop x s dst d)
      (fun hi => FTrackExec.zeroCycleKS lift high h dest destOff slotOff log hi) 512 rfl start).bind (k := 2)
      fun _ done =>
        lift (Kernel.Proofs.ProcessOutExecMapReplay.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.HighCopy.zero_restore h done)

end generalM

section mapM
variable {s : Fin 16} {va sp ret : Addr} {y : View}
variable (lift : ∀ {n : Nat} {x : View} {Q : View → Prop},
    ProcessOutside.Exec.Page.Cert n x Q → FTrackExec w (s ≠ 0) D J K n x Q)
  (high : ∀ p : Addr, 2^32 ≤ p.toNat → ¬ K p)
include lift high

theorem FTrackExec.zeroMapFrameKS (hw : valid w)
    (h : MapCaller s va sp ret x) (c : PageCall s va sp x y)
    (log : ∀ j, j < 4096 → J (frameBase s va + bump j) 0) :
    FTrackExec w (s ≠ 0) D J K 2061 y (PageZero s va sp x) := by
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
  have call := Kernel.Proofs.ProcessOutExecMapReplay.Kernel.Proofs.Registry.PC.MapJournal.smallCallZero c.pc c.rsp stackS stack lo8 back
    h.small.dir_lt (idx va) c.arg
  refine (lift call).bind (k := 2060) fun _ enter => ?_
  have off := (Kernel.Proofs.Direct.HighCert.safeSmall hw s h.small.dir_lt (idx va)).offKey
  have z := enter.entry
  exact (FTrackExec.kzeroPageKS lift high ⟨z.pc,z.sp,z.arg,z.high,z.present,stackS,z.target,z.fetch⟩ off
    (fun ne => Kernel.Proofs.Direct.HighCert.frameOff s va h.small.dir_lt ne)
    (fun ne => frameNotService s va h.small.dir_lt ne) log
    (by simpa using stackS.sub 0 8 (by decide)) lo0).weaken
    fun _ z => c.zeroed h (enter.finish c.rsp z)

theorem FTrackExec.mapPageKS (hw : valid w) (h : MapCaller s va sp ret x)
    (log : memLoad x.ram (pte s va) 64 = 0 → ∀ j, j < 4096 → J (frameBase s va + bump j) 0) :
    FTrackExec w (s ≠ 0) D J K (mapCost x.ram s va) x (MapPost s va sp ret x) := by
  unfold mapCost
  refine (lift
    (Kernel.Proofs.ProcessOutExecMapReplay.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserMap.page_to_branch h)).bind fun _ a => ?_
  split
  · rename_i hole
    refine (lift
      (Kernel.Proofs.ProcessOutExecMapReplay.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserMap.prepare_zero h a hole)).bind
        (k := 2071) fun _ c => ?_
    exact (FTrackExec.zeroMapFrameKS lift high hw h c (log hole)).bind (k := 10) fun _ z =>
      lift (Kernel.Proofs.ProcessOutExecMapReplay.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserMap.after_zero h z hole)
  · exact lift (Kernel.Proofs.ProcessOutExecMapReplay.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserMap.map_existing h a ‹_›)

end mapM

theorem FTrackExec.mapPagePhys {s : Fin 16} {va sp ret : Addr} (hw : valid w)
    (h : MapCaller s va sp ret x)
    (log : memLoad x.ram (pte s va) 64 = 0 → ∀ j, j < 4096 → J (frameBase s va + bump j) 0) :
    FTrackExec w (s ≠ 0) D J execKeep (mapCost x.ram s va) x (MapPost s va sp ret x) :=
  FTrackExec.mapPageKS (fun c => FTrackExec.ofMapJournal c) (fun _ hp => execKeep_high hp) hw h log

end Kernel.Proofs.Direct.SlotModel.HighCert
