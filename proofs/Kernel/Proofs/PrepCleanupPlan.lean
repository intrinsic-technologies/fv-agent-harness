import Kernel.Proofs.PrepCleanupReload
import Kernel.Proofs.PrepCleanupSwitch
import Kernel.Proofs.PrepCleanupJournal
import Kernel.Proofs.AssemblySliceCostCleanup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
open Kernel.Proofs.Direct.UserMap (cr3Addr current_iff)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ownsFp)
open Kernel.Proofs.Direct.Schedule (TrapSwitchReturn)
open Kernel.Spec.Guarantees.Definitions
open Registry.PC.Journal (kept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def CleanTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) : Check := fun k a c o =>
  CheckedCleanup w e sig model k a c o ∧ Frame kept a.cpu.external c.cpu.external ∧
    RunMac.BeforeStore e (raiseSignal (sig k) a) ∧ Registry.PC.skip a

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {model b c d : PlatformState} {s i : Fin 16} {a : Addr} {x : View} {o : StepObs}

theorem CleanTick.ofRich (h : RichStep w e sig k b c o) : CleanTick w e sig model k b c o :=
  ⟨CheckedCleanup.trap h.1.1,h.1.2.1,h.1.2.2,h.2⟩

theorem CleanTick.ofUnmap (h : UnmapTick w e sig model k b c o) : CleanTick w e sig model k b c o :=
  ⟨⟨.inl h.1.1,h.1.2⟩,h.2.1,h.2.2.1,h.2.2.2⟩

theorem CleanTick.ofRoot (h : RootRich w e sig none k b c o) : CleanTick w e sig model k b c o :=
  ⟨⟨.inr h.1.1.1,CleanupStep.tick (.inr h.1.1.1) h.1.1.2,KeyHandoff.trap_switch h.1.1.1⟩,
    h.1.2.1,h.1.2.2,h.2⟩

theorem richUnmapPlan (he : EnvValid c6iMetalLayout e) (sel : Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200fbd) (sp : b.cpu.GPR[4] = a) (ha : ExitStack a)
    (bx : b.cpu.GPR[3] = entryAddr i) (paging : Paging.LayoutWords b.cpu.external)
    (cur : ramReadU32 b.cpu.external KernelLinkMap.pinned.currentSlotAddr = s.val.toUInt32)
    (field : s = i → memLoad b.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) :
    Resume.PlanCost e sig (CleanTick w e sig model) (2 + if s = i then 131099 else 131096) k b
      (fun _ c => Unmapped w e s i a b c) := by
  have cert := Registry.PC.Journal.Checked.SlotModel.FaultDispatch.exit_call
    (x := view b) (i := i) pc sp ha bx
  have plan := richSelected (k := k) (sig := sig) sel he cert (.refl _) fun _ h => h.tables ha
  refine (plan.map (Q := CleanTick w e sig model) fun _ _ _ _ _ h => CleanTick.ofRich h).bind
    (m := if s = i then 131099 else 131096) ?_
  rintro j c ⟨after,_,data,cache,y,call,mt⟩
  have arg := call.caller ha paging (sel.image.slots i) (fun hit => field ((current_iff cur i).mp hit))
  have unmap := richCheckedUnmapCall (model := model) (sig := sig) (k := j) after he mt arg
    (call.slotWord ha cur)
  apply (unmap.map (Q := CleanTick w e sig model) fun _ _ _ _ _ ev => CleanTick.ofUnmap ev).weaken
  rintro _ d ⟨sc,_,data',cache',r⟩
  exact Unmapped.returned ha call mt.ordinary data cache sc data' cache' r.post

section
variable {start : PlatformState} {u : Addr}

theorem richTest (he : EnvValid c6iMetalLayout e) (sel : Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200fc5) (sp : b.cpu.GPR[4] = u) (idx : b.cpu.GPR[15] = bump i.val) :
    Resume.PlanCost e sig (CleanTick w e sig model) (ownerCost b.cpu.external i + 2) k b
      (fun _ c => Tested w e s i u b c) := by
  have cert := Registry.PC.Journal.Checked.SlotModel.FaultDispatch.exit_test (x := view b) (i := i) pc idx
  have plan := richSelected (k := k) (sig := sig) sel he cert (.refl _) fun _ h => h.tables
  apply (plan.map (Q := CleanTick w e sig model) fun _ _ _ _ _ h => CleanTick.ofRich h).weaken
  rintro _ c ⟨sc,_,data,cache,y,h,mt⟩
  obtain ⟨ip,eq,fr,cur,fp⟩ := h.actual mt.ordinary u
  have regs : c.cpu.GPR = b.cpu.GPR := eq
  refine ⟨sc,⟨?_,data,cache,fr⟩,?_,ip,by rw [regs,sp],fp,cur,h.count mt.ordinary⟩
  · rw [regs]
    exact .refl _ _
  · exact h.tables.trans (mt.ordinary.mem.mono fun _ hp => Direct.Inputs.tables hp)

theorem richComparisons (h : Unmapped w e s i u start b) (he : EnvValid c6iMetalLayout e)
    (idx : start.cpu.GPR[15] = bump i.val) :
    Resume.PlanCost e sig (CleanTick w e sig model) (ownerCost start.cpu.external i + 2) k b
      (fun _ c => Tested w e s i u b c) := by
  have saved := (h.effect.keep 15 (by decide) (by decide)).trans idx
  apply (richTest (model := model) (k := k) (sig := sig) he h.selected h.pc h.sp saved).recount
  unfold ownerCost ProcessRun.ownsFp
  rw [h.fp]

theorem richClear (he : EnvValid c6iMetalLayout e) (h : ExitMachine w e b)
    (pc : b.cpu.RIP = 0x200fed) (root : b.cpu.CR3 = c6iMetalLayout.kernelPml4) :
    Resume.PlanCost e sig (CleanTick w e sig model) 1 k b (fun _ c => Cleared w e b c) := by
  have cert := Registry.PC.Journal.Checked.SlotModel.FaultDispatch.exit_clear (x := view b) pc
  have plan := followRich (k := k) (sig := sig) he h.ready h.memory.trap h.seg cert (.refl _)
  apply (plan.history.map (Q := CleanTick w e sig model) fun _ _ _ _ _ hit =>
    CleanTick.ofRich hit).weaken
  rintro l c ⟨path,_,ready,back,seg,keep,data,cache,y,eq,mt⟩
  subst y
  have frame : Frame Direct.Inputs (memStore b.cpu.external 0x20d1f0 0xffffffff#32)
      c.cpu.external := mt.ordinary.mem
  have tables := (clear_tables b.cpu.external).trans
    (frame.mono fun _ hp => Direct.Inputs.tables hp)
  have checked := path.map (Q := Trap.Checked w e sig) fun _ _ _ _ _ hit => hit.1.1.1
  exact ⟨h.ordinary checked ready back seg keep data tables,mt.pc,keep.root.trans root,
    mt.regs,data,cache,frame⟩

end

theorem rootRich (h : ExitCall (view b) a 0x2074ec 0x200fed c6iMetalLayout.kernelPml4 x)
    (ha : ExitStack a) (mt : Matches x (view c)) (he : EnvValid c6iMetalLayout e)
    (sel : Trap.Selected w e s c) :
    Resume.PlanCost e sig (CleanTick w e sig model) 2 k c
      (fun _ d => TrapSwitchReturn w e none c 0x200fed d) := by
  have sp : c.cpu.GPR[4] = (a-8 : Addr) := (congrArg (·[4]) mt.regs).trans h.sp
  have arg : c.cpu.GPR[7] = c6iMetalLayout.kernelPml4 := (congrArg (·[7]) mt.regs).trans h.argReg
  have safe : Inside Direct.Inputs (a-8) 8 := ha.safe.mono fun _ hp => Workspace.input hp
  have rd : memLoad c.cpu.external (a-8) 64 = 0x200fed := (mt.mem.load safe).trans h.fetch
  have plan := richSwitch (k := k) (sig := sig) (i := none) (ret := 0x200fed)
    (Trap.handler he) sel.ready sel.memory.trap sel.seg (mt.pc.trans h.pc) arg trivial
    (sp.symm ▸ safe) (by rw [sp,rd]) (by decide)
  exact plan.map fun _ _ _ _ _ step => CleanTick.ofRoot step

theorem richSwitchPlan (he : EnvValid c6iMetalLayout e) (sel : Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200fe1) (sp : b.cpu.GPR[4] = a) (ha : ExitStack a)
    (root : WordAt b.cpu.external 0x20d010 0x1a00000) :
    Resume.PlanCost e sig (CleanTick w e sig model) 5 k b (fun _ c => KernelExit w e s a b c) := by
  have cert := Registry.PC.Journal.Checked.SlotModel.FaultDispatch.exit_root (x := view b) pc sp ha root
  have plan := richSelected (k := k) (sig := sig) sel he cert (.refl _) fun _ h => h.tables ha
  refine (plan.map (Q := CleanTick w e sig model) fun _ _ _ _ _ h => CleanTick.ofRich h).bind
    (m := 3) ?_
  rintro j c ⟨after,_,data,cache,x,call,tmp⟩
  have mt := tmp.ordinary
  refine (rootRich (model := model) (k := j) (sig := sig) call ha mt he after).bind (m := 1) ?_
  intro l f sw
  have state := (ExitMachine.selected after).switch sw
  apply (richClear (model := model) (k := l) (sig := sig) he state sw.pc sw.selected).weaken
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

theorem richFinish (h : Unmapped w e s i a b c) (he : EnvValid c6iMetalLayout e)
    (ha : ExitStack a) (paging : Paging.LayoutWords b.cpu.external)
    (active : Direct.UserMap.current b.cpu.external i ↔ s = i)
    (test : Tested w e s i a c d) :
    Resume.PlanCost e sig (CleanTick w e sig model) (if s = i then 5 else 0) k d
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
    apply (richSwitchPlan (model := model) (k := k) (sig := sig) he test.selected pc test.sp ha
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

theorem richCleanupPlan (he : EnvValid c6iMetalLayout e) (sel : Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200fbd) (sp : b.cpu.GPR[4] = a) (ha : ExitStack a)
    (bx : b.cpu.GPR[3] = entryAddr i) (idx : b.cpu.GPR[15] = bump i.val)
    (paging : Paging.LayoutWords b.cpu.external)
    (cur : ramReadU32 b.cpu.external KernelLinkMap.pinned.currentSlotAddr = s.val.toUInt32)
    (field : s = i → memLoad b.cpu.external (cr3Addr i) 64 = c6iMetalLayout.slotPml4 i) :
    Resume.PlanCost e sig (CleanTick w e sig model) (cleanupCost b.cpu.external s i) k b
      (fun _ c => Cleaned w e s i a b c) := by
  exact (richUnmapPlan (model := model) he sel pc sp ha bx paging cur field).bind
    fun h => (richComparisons (model := model) h he idx).bind
      fun test => richFinish h he ha paging (current_iff cur i) test

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup
