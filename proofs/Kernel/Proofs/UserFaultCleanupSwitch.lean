import Kernel.Proofs.UserFaultCleanupState
import Kernel.Proofs.UserFaultCleanupEvent
import Kernel.Proofs.UserFaultUnmapSelect

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule (TrapSwitchReturn trap_switch_plan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c d : PlatformState} {s i : Fin 16} {a : Addr} {x : View}

theorem ExitCall.writeRoot (h : ExitCall (view b) a 0x2074ec 0x200fed c6iMetalLayout.kernelPml4 x)
    (ha : ExitStack a) (mt : Matches x (view c)) (he : EnvValid c6iMetalLayout e)
    (sel : Trap.Selected w e s c) :
    Resume.PlanCost e sig (CleanupStep w e sig) 2 k c
      (fun _ d => TrapSwitchReturn w e none c 0x200fed d) := by
  have sp : c.cpu.GPR[4] = (a-8 : Addr) := (congrArg (·[4]) mt.regs).trans h.sp
  have arg : c.cpu.GPR[7] = c6iMetalLayout.kernelPml4 := (congrArg (·[7]) mt.regs).trans h.argReg
  have safe : Inside Direct.Inputs (a-8) 8 := ha.safe.mono fun _ hp => Workspace.input hp
  have rd : memLoad c.cpu.external (a-8) 64 = 0x200fed := (mt.mem.load safe).trans h.fetch
  have plan := trap_switch_plan (k := k) (sig := sig) (i := none) (ret := 0x200fed)
    (Trap.handler he) sel.ready sel.memory.trap sel.seg (mt.pc.trans h.pc) arg trivial
    (sp.symm ▸ safe) (by rw [sp,rd]) (by decide)
  exact plan.map fun _ _ _ _ _ step => .inr step

structure Cleared (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  machine : ExitMachine w e c
  pc : c.cpu.RIP = 0x200ff7
  root : c.cpu.CR3 = c6iMetalLayout.kernelPml4
  regs : c.cpu.GPR = b.cpu.GPR
  data : DataKept b c
  caches : Trap.Caches b c
  frame : Frame Direct.Inputs (memStore b.cpu.external 0x20d1f0 0xffffffff#32) c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem clear_tables (m : Ram) : Frame BootPT.area m (memStore m 0x20d1f0 0xffffffff#32) := by
  apply Frame.afterWrite _ _ _ (.refl _) (by decide)
  intro p hp lo hi
  unfold BootPT.area at hp
  change p.toNat < 0x20d1f0 + 4 at hi
  omega

theorem clearPlan (he : EnvValid c6iMetalLayout e) (h : ExitMachine w e b)
    (pc : b.cpu.RIP = 0x200fed) (root : b.cpu.CR3 = c6iMetalLayout.kernelPml4) :
    Resume.PlanCost e sig (CleanupStep w e sig) 1 k b (fun _ c => Cleared w e b c) := by
  have cert := exit_clear (x := view b) pc
  have plan := Trap.followWith (i := k) (sig := sig) (Trap.handler he)
    h.ready h.memory.trap h.seg (.ofSlot cert) (.refl _)
  apply (plan.history.map (Q := CleanupStep w e sig)
    fun _ _ _ _ _ step => CleanupStep.trap step).weaken
  rintro l c ⟨path,_,ready,back,seg,keep,data,cache,y,eq,mt⟩
  subst y
  have frame : Frame Direct.Inputs (memStore b.cpu.external 0x20d1f0 0xffffffff#32)
      c.cpu.external := mt.ordinary.mem
  have tables := (clear_tables b.cpu.external).trans
    (frame.mono fun _ hp => Direct.Inputs.tables hp)
  exact ⟨h.ordinary path ready back seg keep data tables,mt.pc,keep.root.trans root,
    mt.regs,data,cache,frame⟩

theorem Cleared.effect (h : Cleared w e b c) (i : Fin 16) (a : Addr) : ExitEffect i a b c :=
  ⟨by rw [h.regs]; exact .refl _ _,h.data,h.caches,
    (off_clear _ _ _).trans (h.frame.mono fun _ hp => hp.1)⟩

theorem Cleared.slot (h : Cleared w e b c) : memLoad c.cpu.external 0x20d1f0 32 = 0xffffffff :=
  (h.frame.load (currentSlot.mono fun _ hp => Workspace.input hp)).trans
    (read_back _ _ _ (by decide) (by decide))

structure KernelExit (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (a : Addr)
    (b c : PlatformState) : Prop where
  machine : ExitMachine w e c
  pc : c.cpu.RIP = 0x200ff7
  root : c.cpu.CR3 = c6iMetalLayout.kernelPml4
  sp : c.cpu.GPR[4] = a
  effect : ExitEffect i a b c
  tables : Frame BootPT.area b.cpu.external c.cpu.external
  slot : memLoad c.cpu.external 0x20d1f0 32 = 0xffffffff
  fp : memLoad c.cpu.external 0x20d1f8 32 = memLoad b.cpu.external 0x20d1f8 32
  pages : memLoad c.cpu.external (Direct.UserMap.countAddr i) 64 =
    memLoad b.cpu.external (Direct.UserMap.countAddr i) 64

theorem clear_same {p : Addr} {n : Nat}
    (call : ExitCall (view b) a 0x2074ec 0x200fed c6iMetalLayout.kernelPml4 x)
    (mt : Matches x (view c)) {f : PlatformState} (sw : TrapSwitchReturn w e none c 0x200fed f)
    (clear : Cleared w e f d) (read : Inside Direct.Inputs p (n/8))
    (safe : Separate (a-8) 8 p (n/8)) (other : Separate 0x20d1f0 4 p (n/8)) :
    memLoad d.cpu.external p n = memLoad b.cpu.external p n := by
  refine (clear.frame.load read).trans ((read_past _ _ _ _ _ other).trans ?_)
  refine (sw.frame.load read).trans ((mt.mem.load read).trans ?_)
  rw [call.ram]
  exact read_past _ _ _ _ _ safe

theorem switchPlan (he : EnvValid c6iMetalLayout e) (sel : Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200fe1) (sp : b.cpu.GPR[4] = a) (ha : ExitStack a)
    (root : WordAt b.cpu.external 0x20d010 0x1a00000) :
    Resume.PlanCost e sig (CleanupStep w e sig) 5 k b (fun _ c => KernelExit w e s a b c) := by
  have cert := exit_root (x := view b) pc sp ha root
  have plan := sel.followSlot (k := k) (sig := sig) he cert (.refl _) fun _ h => h.tables ha
  refine (plan.map (Q := CleanupStep w e sig) fun _ _ _ _ _ h => CleanupStep.trap h).bind
    (m := 3) ?_
  rintro j c ⟨after,_,data,cache,x,call,mt⟩
  refine (call.writeRoot (k := j) (sig := sig) ha mt he after).bind (m := 1) ?_
  intro l f sw
  have state := (ExitMachine.selected after).switch sw
  apply (clearPlan (k := l) (sig := sig) he state sw.pc sw.selected).weaken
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

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
