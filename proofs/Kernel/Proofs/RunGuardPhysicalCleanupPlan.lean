import Kernel.Proofs.RunGuardPhysicalCleanupClear
import Kernel.Proofs.RunGuardPhysicalUnmapPlan
import Kernel.Proofs.ScheduleRunParkSwitchTrace
import Kernel.Proofs.RunGuardExitTyped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserMap (cr3Addr current_iff)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ownsFp)
open Kernel.Proofs.Direct.Schedule (TrapSwitchReturn)
open Kernel.Proofs.Direct.RunGuardCold
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {model b c d : PlatformState} {s i : Fin 16} {a ad ret : Addr} {x : View} {o : StepObs}

inductive CleanupEvent (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (b c : PlatformState) (o : StepObs) : Prop
  | event : Event w e sig k b c o → CleanupEvent w e sig k b c o
  | switch : ParkSwitchTick w e sig none k b c o → CleanupEvent w e sig k b c o
  | clear : ClearTick w e sig k b c o → CleanupEvent w e sig k b c o

theorem CleanupEvent.clean (t : CleanupEvent w e sig k b c o) (edge : Edge e sig k b c o) :
    CleanTick w e sig model k b c o := by
  cases t with
  | event h => exact CleanTick.ofUnmap (h.unmap edge)
  | switch h => exact CleanTick.ofRoot h.root
  | clear h => exact CleanTick.ofRich h.rich

theorem CleanupEvent.rx (t : CleanupEvent w e sig k b c o) :
    b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
  cases t with
  | event h => exact h.rx
  | switch h => exact h.rx
  | clear h => exact h.detail.rx

theorem CleanupEvent.frame (t : CleanupEvent w e sig k b c o) (hw : valid w) :
    Frame ClearBytes b.cpu.external c.cpu.external := by
  cases t with
  | event h =>
    apply h.frame.mono
    rintro p (old | other)
    · exact .inl (.inl old)
    · exact .inl (.inr (.inr other))
  | switch h => exact h.stable.mono fun _ hp => Direct.Inputs.stable hw hp.input
  | clear h => exact h.detail.control.1.1.1.2.2

section
variable {start : PlatformState} {u : Addr}

theorem ownerTest (he : EnvValid c6iMetalLayout e) (sel : Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200fc5) (sp : b.cpu.GPR[4] = u) (idx : b.cpu.GPR[15] = bump i.val) :
    Resume.PlanCost e sig (CleanupEvent w e sig) (ownerCost b.cpu.external i + 2) k b
      (fun _ c => Tested w e s i u b c) := by
  have cert := Registry.PC.UnmapJournal.Checked.SlotModel.FaultDispatch.exit_test (x := view b) (i := i) pc idx
  have plan := selected (k := k) (sig := sig) sel he cert (.refl _) fun _ h => h.tables
  apply (plan.map (Q := CleanupEvent w e sig) fun _ _ _ _ _ h => .event h).weaken
  rintro _ c ⟨sc,_,data,cache,y,h,mt⟩
  obtain ⟨ip,eq,fr,cur,fp⟩ := h.actual mt u
  have regs : c.cpu.GPR = b.cpu.GPR := eq
  refine ⟨sc,⟨?_,data,cache,fr⟩,?_,ip,by rw [regs,sp],fp,cur,h.count mt⟩
  · rw [regs]
    exact .refl _ _
  · exact h.tables.trans (mt.mem.mono fun _ hp => Direct.Inputs.tables hp)

theorem comparisons (h : Unmapped w e s i u start b) (he : EnvValid c6iMetalLayout e)
    (idx : start.cpu.GPR[15] = bump i.val) :
    Resume.PlanCost e sig (CleanupEvent w e sig) (ownerCost start.cpu.external i + 2) k b
      (fun _ c => Tested w e s i u b c) := by
  have saved := (h.effect.keep 15 (by decide) (by decide)).trans idx
  apply (ownerTest (k := k) (sig := sig) he h.selected h.pc h.sp saved).recount
  unfold ownerCost ProcessRun.ownsFp
  rw [h.fp]

end

theorem switchRoot (h : ExitCall (view b) a 0x2074ec 0x200fed c6iMetalLayout.kernelPml4 x)
    (ha : ExitStack a) (mt : Matches x (view c)) (he : EnvValid c6iMetalLayout e)
    (sel : Trap.Selected w e s c) :
    Resume.PlanCost e sig (CleanupEvent w e sig) 2 k c
      (fun _ d => TrapSwitchReturn w e none c 0x200fed d) := by
  have sp : c.cpu.GPR[4] = (a-8 : Addr) := (congrArg (·[4]) mt.regs).trans h.sp
  have arg : c.cpu.GPR[7] = c6iMetalLayout.kernelPml4 := (congrArg (·[7]) mt.regs).trans h.argReg
  have safe : Inside Direct.Inputs (a-8) 8 := ha.safe.mono fun _ hp => Workspace.input hp
  have rd : memLoad c.cpu.external (a-8) 64 = 0x200fed := (mt.mem.load safe).trans h.fetch
  have plan := parkSwitchTrace (k := k) (sig := sig) (i := none) (ret := 0x200fed)
    (Trap.handler he) sel.ready sel.memory.trap sel.seg (mt.pc.trans h.pc) arg trivial
    (sp.symm ▸ safe) (by rw [sp,rd]) (by decide)
  exact plan.map fun _ _ _ _ _ step => .switch step

theorem switchPlan (he : EnvValid c6iMetalLayout e) (sel : Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200fe1) (sp : b.cpu.GPR[4] = a) (ha : ExitStack a)
    (root : WordAt b.cpu.external 0x20d010 0x1a00000) :
    Resume.PlanCost e sig (CleanupEvent w e sig) 5 k b (fun _ c => KernelExit w e s a b c) := by
  have cert := Registry.PC.UnmapJournal.Checked.SlotModel.FaultDispatch.exit_root (x := view b) pc sp ha root
  have plan := selected (k := k) (sig := sig) sel he cert (.refl _) fun _ h => h.tables ha
  refine (plan.map (Q := CleanupEvent w e sig) fun _ _ _ _ _ h => .event h).bind
    (m := 3) ?_
  rintro j c ⟨after,_,data,cache,x,call,mt⟩
  refine (switchRoot (k := j) (sig := sig) call ha mt he after).bind (m := 1) ?_
  intro l f sw
  have state := (ExitMachine.selected after).switch sw
  have tail := clearPlan (k := l) (sig := sig) he state sw.pc sw.selected
  apply (tail.map (Q := CleanupEvent w e sig) fun _ _ _ _ _ step => .clear step).weaken
  intro _ d clear
  have ptr : c.cpu.GPR[4] = (a-8 : Addr) := (congrArg (·[4]) mt.regs).trans call.sp
  have first := ExitEffect.call call mt ha data cache s
  have keep : ∀ {m n : Ram}, Frame Direct.Inputs m n → Frame BootPT.area m n :=
    fun fr => fr.mono fun _ hp => Direct.Inputs.tables hp
  have tables := (((call.tables ha).trans (keep mt.mem)).trans (keep sw.frame)).trans
    ((clear_tables _).trans (keep clear.frame))
  refine ⟨clear.machine,clear.pc,clear.root,?_,
    (first.trans (.switch sw s a)).trans (clear.effect s a),tables,clear.slot,?_,?_⟩
  · rw [clear.regs,sw.sp,ptr,BitVec.sub_add_cancel]
  · apply clear_same call mt sw clear (fpuOwner.mono fun _ hp => Workspace.input hp) _ (by decide)
    have := ha.lo
    have := ha.hi
    have := ha.word
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · have input : Inside Direct.Inputs (Direct.UserMap.countAddr s) 8 :=
      (Direct.UserMap.count_workspace s).mono fun _ hp => .inl hp
    apply clear_same call mt sw clear input
    all_goals
      have := ha.lo
      have := ha.hi
      have := ha.word
      have := Direct.UserMap.count_nat s
      unfold Separate
      try simp only [BitVec.reduceToNat]
      omega

theorem finishCleanup (h : Unmapped w e s i a b c) (he : EnvValid c6iMetalLayout e)
    (ha : ExitStack a) (paging : Paging.LayoutWords b.cpu.external)
    (active : Direct.UserMap.current b.cpu.external i ↔ s = i)
    (test : Tested w e s i a c d) :
    Resume.PlanCost e sig (CleanupEvent w e sig) (if s = i then 5 else 0) k d
      (fun _ f => Cleaned w e s i a b f) := by
  have pc := test.pc
  have current : Direct.UserMap.current c.cpu.external i ↔ s = i := by
    unfold Direct.UserMap.current at active ⊢
    rw [h.slot]
    exact active
  have fp := test.fp
  unfold afterOwner ownsFp at fp
  rw [h.fp] at fp
  have first := h.effect.trans test.effect
  have count := test.count.trans h.count
  have inst := h.installed.frame (test.tables.mono fun p hp => UserState.pages_area i p hp)
  by_cases same : s = i
  · subst i
    rw [ite_eq_left (current.mpr rfl)] at pc
    rw [ite_eq_left rfl]
    have root := (OffExit.paging ha first.frame paging).root
    apply (switchPlan (k := k) (sig := sig) he test.selected pc test.sp ha
      root).weaken
    intro _ f sw
    exact ⟨sw.machine,first.trans sw.effect,sw.pc,sw.sp,sw.fp.trans fp,
      sw.slot.trans (ite_eq_left rfl).symm,sw.root.trans (ite_eq_left rfl).symm,sw.pages.trans count,
      inst.frame (sw.tables.mono fun p hp => UserState.pages_area s p hp)⟩
  · rw [ite_eq_right (mt current.mp same)] at pc
    rw [ite_eq_right same]
    exact .here ⟨.selected test.selected,first,pc,test.sp,fp,
      (test.slot.trans h.slot).trans (ite_eq_right same).symm,
      test.selected.root.trans (ite_eq_right same).symm,count,inst⟩

theorem cleanupPlan (he : EnvValid c6iMetalLayout e) (sel : Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200fbd) (sp : b.cpu.GPR[4] = a) (ha : ExitStack a)
    (bx : b.cpu.GPR[3] = entryAddr i) (idx : b.cpu.GPR[15] = bump i.val)
    (paging : Paging.LayoutWords b.cpu.external)
    (cur : ramReadU32 b.cpu.external KernelLinkMap.pinned.currentSlotAddr = s.val.toUInt32)
    (field : s = i → memLoad b.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) :
    Resume.PlanCost e sig (CleanupEvent w e sig) (cleanupCost b.cpu.external s i) k b
      (fun _ c => Cleaned w e s i a b c) := by
  have plan := unmapPlan (k := k) (sig := sig) he sel pc sp ha bx paging cur field
  exact (plan.map (Q := CleanupEvent w e sig) fun _ _ _ _ _ step => .event step).bind
    fun h => (comparisons h he idx).bind
      fun test => finishCleanup h he ha paging (current_iff cur i) test

theorem orphanTrace (h : ReleaseVisit w e sig i i ad ret k b j c)
    (he : EnvValid c6iMetalLayout e) (ha : ExitStack ad) (old : UserState.Image b.cpu.external)
    (field : memLoad c.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) :
    Resume.PlanCost e sig (CleanupEvent w e sig) (cleanupCost b.cpu.external i i) j c
      (fun l d => Span e sig (CleanupStep w e sig) k b l d ∧ Span e sig (Tick w e sig) j c l d ∧
        j + cleanupCost b.cpu.external i i ≤ l ∧ ProcessRun.OrphanEntry w e i ad ret b d) := by
  have plan := cleanupPlan (k := j) (sig := sig) he h.entry.selected
    h.entry.pc h.entry.sp ha h.entry.regs.proc h.entry.regs.idx h.entry.paging h.current (fun _ => field)
  apply (plan.recount h.entry.cost).history.weaken
  rintro l d ⟨path,len,out⟩
  have reset := path.map (Q := CleanupStep w e sig) fun _ _ _ _ edge tick =>
    (tick.clean (model := b) edge).1.1
  exact ⟨h.steps.trans reset,path.map (fun _ _ _ _ edge tick => CleanTick.tick (tick.clean (model := b) edge)),
    len,h.entry.active ha old h.steps reset out⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup.Physical
