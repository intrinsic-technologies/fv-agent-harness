import Kernel.Proofs.ScheduleRunPidFresh
import Kernel.Proofs.FxStateFrames

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k l : Nat} {a b c : PlatformState} {i : Fin 16} {v ip sp : Addr}

private theorem saveToLoad (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (loc : SaveSite i b) (mx : FxState.ValidMXCSR b.cpu.MXCSR) :
    Resume.PlanCost e sig (Logged e sig (SaveCheck w e sig i)) 4 k b (fun _ c =>
      Selected w e i c ∧ LoadSite (successor i) c ∧
      Frame (BeforeLoad i) b.cpu.external c.cpu.external ∧ FxState.ValidSlot c.cpu.external i) := by
  refine (save_owner_logged (k := k) env sel loc).bind (m := 2) ?_
  rintro l a ⟨sa,back⟩
  have proof := Registry.PC.Journal.Checked.SlotModel.Schedule.saved_call loc back
  have plan := sa.followLogged (k := l) (sig := sig) env proof (.refl _)
    (fun _ call => (held_call call i).mono fun _ hp => .inl hp)
  apply (Logged.lift (Q := SaveCheck w e sig i) plan (fun step => .inl step)).weaken
  rintro _ c ⟨sc,_,_,_,call,mt⟩
  have done : Frame OutsideScan a.cpu.external c.cpu.external :=
    (call_scan_frame call).trans (mt.mem.mono fun _ hp => hp.1)
  refine ⟨sc,load_site call mt,?_,(back.valid mx).frame (done.mono ?_)⟩
  · exact (back.frame.mono fun _ hp => ⟨hp.1.1,hp.2⟩).trans (done.mono fun _ hp => hp.1)
  · intro p hp
    have := FxState.Save.region_bounds i hp
    exact ⟨.inl (FxState.Save.region_workspace i hp),by unfold Window; omega⟩

theorem changeWithImage (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (atSched : SysTransition.AtSchedule (view b))
    (cur : current b.cpu.external = (slotNum i).setWidth 32)
    (owned : owner b.cpu.external = (slotNum i).setWidth 32)
    (run : memLoad b.cpu.external (fieldAddr (successor i) 688) 32 = 1)
    (mx : FxState.ValidMXCSR b.cpu.MXCSR) (fx : FxState.ValidSlot b.cpu.external (successor i))
    (root : memLoad b.cpu.external (fieldAddr (successor i) 728) 64 =
      c6iMetalLayout.slotPml4 (successor i))
    (fs : memLoad b.cpu.external (fieldAddr (successor i) 736) 64 = v) (low : v.toNat < 2^47) :
    Resume.PlanCost e sig (Logged e sig (ChangeDetail w e sig i)) 83 k b (fun _ c =>
      Changed w e i v b c ∧ FxState.ValidSlot c.cpu.external i) := by
  have start := to_save_logged (sig := sig) (k := k) env sel atSched cur owned run
  let post := fun (_ : Nat) (c : PlatformState) =>
    ∃ a, Selected w e i a ∧ Frame (BeforeLoad i) b.cpu.external a.cpu.external ∧
      Loaded w e (successor i) v a c ∧ FxState.ValidSlot a.cpu.external i
  have plan : Resume.PlanCost e sig (Logged e sig (ChangeDetail w e sig i)) 83 k b post := by
    refine (Logged.lift (Q := ChangeDetail w e sig i) start.history
      (fun step => .inl (.inl step))).bind (m := 31) ?_
    rintro l x ⟨path,_,sx,whereSave,early⟩
    have save := saveToLoad (sig := sig) (k := l) env sx whereSave (Logged.mxcsr path mx)
    refine (Logged.lift (Q := ChangeDetail w e sig i) save (fun step => .inl step)).bind
      (m := 27) ?_
    rintro j a ⟨sa,loc,late,saved⟩
    have fr := (early.mono (fun _ (hp : BeforeLoad i _) => hp.1)).trans late
    have dest := load_target sa fr cur fx root fs low
    have last := install_slot_logged (sig := sig) (k := j) env sa.ready sa.kernel loc dest
    apply (Logged.lift (Q := ChangeDetail w e sig i) last (fun step => .inr step)).weaken
    exact fun h => ⟨a,sa,fr,h.1,saved⟩
  apply plan.history.weaken
  rintro _ c ⟨path,_,a,sa,fr,res,saved⟩
  refine ⟨change_finish env sel atSched (Logged.span path) sa fr res,?_⟩
  have eq : memLoad c.cpu.external (FxState.slot i + 24) 32 =
      memLoad a.cpu.external (FxState.slot i + 24) 32 :=
    res.frame.load (n := 32) (InstallBytes.field i (off := 24) (len := 4) (by decide))
  unfold FxState.ValidSlot
  rw [eq]
  exact saved

theorem FreshVisit.savedImageFrame (out : FreshVisit w e sig i ip sp k b l c) (u : Fin 16) :
    Frame (fun p => RoleLoader.SavedRegion u p ∨ FxState.Save.region u p)
      b.cpu.external c.cpu.external := by
  obtain ⟨_,_,y,z,_,_,restore,pop,_,_,visit,_⟩ := out
  let P := fun p => RoleLoader.SavedRegion u p ∨ FxState.Save.region u p
  have limits {p : Addr} (hp : P p) :
      0x20d210 + 912*u.val ≤ p.toNat ∧ p.toNat < 0x20d210 + 912*u.val + 744 ∧
      (p.toNat < 0x20d210 + 912*u.val + 688 ∨ 0x20d210 + 912*u.val + 728 ≤ p.toNat) := by
    unfold P RoleLoader.SavedRegion FxState.Save.region Window at hp
    rw [RoleLoader.proc_nat] at hp
    omega
  have fr : Frame P b.cpu.external y.ram := by
    apply restore.frame.mono
    intro p hp
    have := limits hp
    unfold OutsideRestore OutsideTF stackTF Window
    rw [mode_nat]
    simp only [BitVec.reduceToNat]
    by_cases eq : i.val = u.val <;> omega
  have flags : Frame P y.ram z.ram := by
    rw [pop.ram]
    unfold flagsRam
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro p hp lo hi
    have := limits hp
    simp only [BitVec.reduceToNat] at lo hi
    omega
  refine (fr.trans flags).trans (visit.entered.frame.mono ?_)
  intro p hp
  have := limits hp
  exact Workspace.input (.inl ⟨by omega,by omega⟩)

theorem LoggedVisit.savedFrame (out : LoggedVisit w e sig i ip sp k b l c) (u : Fin 16) :
    Frame (RoleLoader.SavedRegion u) b.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,_,changed,_,fresh⟩ := out
  refine (changed.frame.mono ?_).trans ((fresh.savedImageFrame u).mono fun _ hp => .inl hp)
  intro p hp
  have h := StartupBytes.context (i := u) (.inl hp)
  have low := h.2.1
  unfold offStack Window at low
  refine ⟨h.1,by unfold Window; omega,h.2.2.1,h.2.2.2,?_⟩
  unfold RoleLoader.SavedRegion Window at hp
  rw [RoleLoader.proc_nat] at hp
  unfold FxState.Save.region Window
  rw [FxState.slot_nat]
  by_cases eq : i.val = u.val <;> omega

theorem LoggedVisit.controlWord (out : LoggedVisit w e sig i ip sp k b l c) (u : Fin 16)
    (off : Nat) (word : off = 728 ∨ off = 736) :
    memLoad c.cpu.external (fieldAddr u off) 64 = memLoad b.cpu.external (fieldAddr u off) 64 := by
  have area := InstallBytes.field u (off := off) (len := 8) (by omega)
  apply (out.savedFrame u).load
  refine ⟨area.1,area.2.1,?_⟩
  intro p lo hi
  rw [ProcessRun.field_nat u (by omega : off ≤ 912)] at lo hi
  right
  unfold Window
  rw [RoleLoader.proc_nat]
  omega

theorem switchWithImage (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (atSched : SysTransition.AtSchedule (view b))
    (cur : current b.cpu.external = (slotNum i).setWidth 32)
    (owned : owner b.cpu.external = (slotNum i).setWidth 32)
    (run : memLoad b.cpu.external (fieldAddr (successor i) 688) 32 = 1)
    (mx : FxState.ValidMXCSR b.cpu.MXCSR)
    (ctx : RoleLoader.Context b.cpu.external (successor i) ip sp)
    (ipLow : ip.toNat < 2^47) (spLow : sp.toNat < 2^47) :
    Resume.PlanCost e sig (Logged e sig (VisitStep w e sig i)) 240 k b (fun l c =>
      LoggedVisit w e sig i ip sp k b l c ∧ FxState.ValidSlot c.cpu.external i) := by
  have first := changeWithImage (sig := sig) (k := k) (v := 0) env sel atSched cur owned run mx
    (FxState.valid_loaded (i := successor i) ctx.fx) ctx.root ctx.fs (by decide)
  refine (Logged.lift (Q := VisitStep w e sig i) first.history (fun s => .inl s)).bind
    (m := 157) ?_
  rintro j a ⟨path,lo,changed,saved⟩
  have last := changed.freshLogged (k := j) (sig := sig) env ctx ipLow spLow
  apply (Logged.lift (Q := VisitStep w e sig i) last.history (fun s => .inr s)).weaken
  rintro l c ⟨tail,hi,out⟩
  exact ⟨⟨j,a,lo,hi,path,changed,tail,out⟩,saved.frame ((out.savedImageFrame i).mono fun _ hp => .inr hp)⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
