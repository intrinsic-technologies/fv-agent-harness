import Kernel.Proofs.ScheduleRunChangeCall
import Kernel.Proofs.ScheduleRunStartupFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a b c : PlatformState} {i : Fin 16} {p v : Addr} {m : Ram} {y : View}

def BeforeLoad (i : Fin 16) (p : Addr) : Prop := OutsideScan p ∧ ¬ FxState.Save.region i p

omit [Kernel.Proofs.NetworkConfig] in
theorem BeforeLoad.change (hp : ChangeBytes i p) : BeforeLoad i p :=
  ⟨⟨hp.1,hp.2.1⟩,hp.2.2.2.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem BeforeLoad.current (i : Fin 16) : Inside (BeforeLoad i) 0x20d1f0 4 := by
  refine ⟨currentSlot.1,currentSlot.2.1,fun p lo hi =>
    ⟨⟨(currentSlot.2.2 p lo hi).input,?_⟩,?_⟩⟩
  · simp only [BitVec.reduceToNat] at lo hi
    unfold Window
    omega
  · intro hit
    have := FxState.Save.region_bounds i hit
    simp only [BitVec.reduceToNat] at hi
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem BeforeLoad.successorBytes (hp : RoleLoader.ContextRegion (successor i) p) :
    BeforeLoad i p :=
  .change (ChangeBytes.context (successor_ne i) hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem BeforeLoad.control {off : Nat} (lo : 728 ≤ off) (hi : off + 8 ≤ 744) (i : Fin 16) :
    Inside (BeforeLoad i) (fieldAddr (successor i) off) 8 := by
  have inner := InstallBytes.field (successor i) (off := off) (len := 8) (by omega)
  refine ⟨inner.1,inner.2.1,fun q h1 h2 => BeforeLoad.successorBytes (.inl (.inr ?_))⟩
  rw [Direct.ProcessRun.field_nat _ (off := off) (by omega)] at h1 h2
  unfold Window
  rw [RoleLoader.proc_nat]
  omega

theorem load_target (sel : Selected w e i a)
    (fr : Frame (BeforeLoad i) m a.cpu.external)
    (cur : current m = (slotNum i).setWidth 32)
    (fx : FxState.ValidSlot m (successor i))
    (root : memLoad m (fieldAddr (successor i) 728) 64 = c6iMetalLayout.slotPml4 (successor i))
    (fs : memLoad m (fieldAddr (successor i) 736) 64 = v) (low : v.toNat < 2^47) :
    LoadTarget (successor i) v a.cpu.external := by
  have image : Frame (FxState.Save.region (successor i)) m a.cpu.external :=
    fr.mono fun _ hp => BeforeLoad.successorBytes (.inr (.inl hp))
  have same : current a.cpu.external = (slotNum i).setWidth 32 :=
    (fr.load (n := 32) (BeforeLoad.current i)).trans cur
  exact ⟨fx.frame image,(sel.image.slots (successor i)).supervisor,
    by rw [same]; exact different_slot i,
    (fr.load (n := 64) (BeforeLoad.control (off := 728) (by decide) (by decide) i)).trans root,
    (fr.load (n := 64) (BeforeLoad.control (off := 736) (by decide) (by decide) i)).trans fs,low⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem load_site (call : AtCall i m 0x2074c0 0x201f90 (procAddr i) y)
    (mt : Matches y (view b)) : LoadSite i b := by
  have regs : b.cpu.GPR = y.regs := mt.regs
  have rd : Inside Inputs 0x123ff18 8 := by direct_bounds
  exact ⟨mt.pc.trans call.pc,by rw [regs,call.sp],by rw [regs,call.src],
    regs.symm ▸ call.saved,(mt.mem.load (n := 64) rd).trans call.word⟩

theorem from_save (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (loc : SaveSite i b) :
    Resume.PlanCost e sig (SaveCheck w e sig i) 4 k b (fun _ c =>
      Selected w e i c ∧ LoadSite (successor i) c ∧
      Frame (BeforeLoad i) b.cpu.external c.cpu.external) := by
  refine (save_owner (k := k) env sel loc).bind (m := 2) ?_
  rintro l a ⟨sa,back⟩
  have proof := saved_call loc back
  have plan := sa.follow (k := l) (sig := sig) env proof (.refl _)
    (fun _ call => (held_call call i).mono fun _ hp => .inl hp)
  apply (plan.map (Q := SaveCheck w e sig i) (fun _ _ _ _ _ step => .inl step)).weaken
  rintro _ c ⟨sc,_,_,y,call,mt⟩
  refine ⟨sc,load_site call mt,?_⟩
  have done : Frame OutsideScan a.cpu.external c.cpu.external :=
    (call_scan_frame call).trans (mt.mem.mono fun _ hp => hp.1)
  exact (back.frame.mono fun _ hp => ⟨hp.1.1,hp.2⟩).trans (done.mono fun _ hp => hp.1)

theorem to_load (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (atSched : SysTransition.AtSchedule (view b))
    (cur : current b.cpu.external = (slotNum i).setWidth 32)
    (owned : owner b.cpu.external = (slotNum i).setWidth 32)
    (run : memLoad b.cpu.external (fieldAddr (successor i) 688) 32 = 1) :
    Resume.PlanCost e sig (SaveCheck w e sig i) 56 k b (fun _ c =>
      Selected w e i c ∧ LoadSite (successor i) c ∧
      Frame (BeforeLoad i) b.cpu.external c.cpu.external) := by
  have start := to_save (sig := sig) (k := k) env sel atSched cur owned run
  refine (start.map (Q := SaveCheck w e sig i) (fun _ _ _ _ _ step => .inl step)).bind (m := 4) ?_
  rintro l a ⟨sa,loc,fr⟩
  apply (from_save (sig := sig) (k := l) env sa loc).weaken
  rintro _ c ⟨sc,site,f⟩
  exact ⟨sc,site,(fr.mono fun _ hp => hp.1).trans f⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
