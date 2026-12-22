import Kernel.Proofs.ScheduleRunLogInstall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c : PlatformState} {i : Fin 16} {v ip sp pc : Addr} {x y : View} {gs : Bool} {pid : BitVec 32}

theorem next_plan_logged (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (atSched : SysTransition.AtSchedule (view b))
    (cur : current b.cpu.external = (slotNum i).setWidth 32)
    (run : memLoad b.cpu.external (fieldAddr (successor i) 688) 32 = 1) :
    Resume.PlanCost e sig (Logged e sig (KernelChecked w e sig)) 38 k b (fun _ c =>
      Selected w e i c ∧ Kept b c ∧ DataKept b c ∧ NextSelection i (view b) (view c) ∧
      (∀ u, Preserved u b.cpu.external c.cpu.external) ∧
      Frame OutsideScan b.cpu.external c.cpu.external) := by
  have cert := Registry.PC.Journal.Checked.SlotModel.Schedule.scan_candidate_plan atSched cur run
  apply (sel.followLogged (k := k) (sig := sig) env cert (.refl _)
    (fun _ h => (h.1.held i).mono fun _ hp => .inl hp)).history.weaken
  rintro _ c ⟨path,_,post,keep,data,y,⟨n,f⟩,mt⟩
  have fr : Frame OutsideScan b.cpu.external c.cpu.external :=
    f.trans (mt.mem.mono fun _ hp => hp.1)
  have held (u : Fin 16) : Frame (HeldBytes u) b.cpu.external c.cpu.external :=
    fr.mono fun _ hp => OutsideScan.held hp
  refine ⟨post,keep,data,⟨mt.pc.trans n.pc,?_,?_,?_,?_,held⟩,
    fun u => Preserved.kernel (Logged.span path) sel.ready post.ready (held u),fr⟩
  · rw [mt.regs,n.sp]
  · rw [mt.regs,n.ax]
  · rw [mt.regs,n.tf]
  exact (mt.mem.load (n := 64) (by direct_bounds)).trans n.ret

theorem to_save_logged (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (atSched : SysTransition.AtSchedule (view b))
    (cur : current b.cpu.external = (slotNum i).setWidth 32)
    (owned : owner b.cpu.external = (slotNum i).setWidth 32)
    (run : memLoad b.cpu.external (fieldAddr (successor i) 688) 32 = 1) :
    Resume.PlanCost e sig (Logged e sig (KernelChecked w e sig)) 52 k b (fun _ c =>
      Selected w e i c ∧ SaveSite i c ∧ Frame OutsideScan b.cpu.external c.cpu.external) := by
  refine (next_plan_logged (k := k) env sel atSched cur run).bind (m := 14) ?_
  rintro l a ⟨sa,_,_,picked,_,fr⟩
  have old : owner (view a).ram = (slotNum i).setWidth 32 :=
    (fr.load (n := 32) scan_owner).trans owned
  have proof := Registry.PC.Journal.Checked.SlotModel.Schedule.select_save picked old
  apply (sa.followLogged (k := l) (sig := sig) env proof (.refl _)
    (fun _ call => (held_call call.1 i).mono fun _ hp => .inl hp)).weaken
  rintro _ c ⟨sc,_,_,y,⟨call,dst⟩,mt⟩
  exact ⟨sc,save_site call dst mt,
    fr.trans ((call_scan_frame call).trans (mt.mem.mono fun _ hp => hp.1))⟩

theorem from_save_logged (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (loc : SaveSite i b) :
    Resume.PlanCost e sig (Logged e sig (SaveCheck w e sig i)) 4 k b (fun _ c =>
      Selected w e i c ∧ LoadSite (successor i) c ∧
      Frame (BeforeLoad i) b.cpu.external c.cpu.external) := by
  refine (save_owner_logged (k := k) env sel loc).bind (m := 2) ?_
  rintro l a ⟨sa,back⟩
  have proof := Registry.PC.Journal.Checked.SlotModel.Schedule.saved_call loc back
  have plan := sa.followLogged (k := l) (sig := sig) env proof (.refl _)
    (fun _ call => (held_call call i).mono fun _ hp => .inl hp)
  apply (Logged.lift (Q := SaveCheck w e sig i) plan (fun step => .inl step)).weaken
  rintro _ c ⟨sc,_,_,y,call,mt⟩
  refine ⟨sc,load_site call mt,?_⟩
  have done : Frame OutsideScan a.cpu.external c.cpu.external :=
    (call_scan_frame call).trans (mt.mem.mono fun _ hp => hp.1)
  exact (back.frame.mono fun _ hp => ⟨hp.1.1,hp.2⟩).trans (done.mono fun _ hp => hp.1)

theorem to_load_logged (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (atSched : SysTransition.AtSchedule (view b))
    (cur : current b.cpu.external = (slotNum i).setWidth 32)
    (owned : owner b.cpu.external = (slotNum i).setWidth 32)
    (run : memLoad b.cpu.external (fieldAddr (successor i) 688) 32 = 1) :
    Resume.PlanCost e sig (Logged e sig (SaveCheck w e sig i)) 56 k b (fun _ c =>
      Selected w e i c ∧ LoadSite (successor i) c ∧
      Frame (BeforeLoad i) b.cpu.external c.cpu.external) := by
  have start := to_save_logged (sig := sig) (k := k) env sel atSched cur owned run
  refine (Logged.lift (Q := SaveCheck w e sig i) start (fun step => .inl step)).bind (m := 4) ?_
  rintro l a ⟨sa,loc,fr⟩
  apply (from_save_logged (sig := sig) (k := l) env sa loc).weaken
  rintro _ c ⟨sc,site,f⟩
  exact ⟨sc,site,(fr.mono fun _ hp => hp.1).trans f⟩

theorem change_plan_logged (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (atSched : SysTransition.AtSchedule (view b))
    (cur : current b.cpu.external = (slotNum i).setWidth 32)
    (owned : owner b.cpu.external = (slotNum i).setWidth 32)
    (run : memLoad b.cpu.external (fieldAddr (successor i) 688) 32 = 1)
    (fx : FxState.ValidSlot b.cpu.external (successor i))
    (root : memLoad b.cpu.external (fieldAddr (successor i) 728) 64 =
      c6iMetalLayout.slotPml4 (successor i))
    (fs : memLoad b.cpu.external (fieldAddr (successor i) 736) 64 = v) (low : v.toNat < 2^47) :
    Resume.PlanCost e sig (Logged e sig (ChangeDetail w e sig i)) 83 k b (fun _ c => Changed w e i v b c) := by
  let post := fun (_ : Nat) (c : PlatformState) =>
    ∃ a, Selected w e i a ∧ Frame (BeforeLoad i) b.cpu.external a.cpu.external ∧
      Loaded w e (successor i) v a c
  have plan : Resume.PlanCost e sig (Logged e sig (ChangeDetail w e sig i)) 83 k b post := by
    have first := to_load_logged (sig := sig) (k := k) env sel atSched cur owned run
    refine (Logged.lift (Q := ChangeDetail w e sig i) first (fun step => .inl step)).bind
      (m := 27) ?_
    rintro j a ⟨sa,loc,fr⟩
    have dest := load_target sa fr cur fx root fs low
    have last := install_slot_logged (sig := sig) (k := j) env sa.ready sa.kernel loc dest
    apply (Logged.lift (Q := ChangeDetail w e sig i) last (fun step => .inr step)).weaken
    intro _ _ h
    exact ⟨a,sa,fr,h.1⟩
  apply plan.history.weaken
  rintro _ _ ⟨path,_,a,sa,fr,res⟩
  exact change_finish env sel atSched (Logged.span path) sa fr res

end Kernel.Proofs.Direct.SlotModel.Schedule
