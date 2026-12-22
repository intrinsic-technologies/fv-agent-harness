import Kernel.Proofs.ScheduleRunMsr
import Kernel.Proofs.SlotModelPlan
import Kernel.Proofs.BootContinuationSlotSite

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k i : Nat}
variable {b a c : PlatformState} {o : StepObs} {t : BusCpu} {v : Addr} {gs : Bool}

structure Control (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  ready : SlotModel.Ready w e b
  clear : ¬Resume.Pending (raiseSignal (sig k) b)
  live : Live.Tracked w e sig k b c o
  replay : BootPair.ModelReplay w e sig k b
  stores : storesAt e (raiseSignal (sig k) b) = []
  service : ∃ u, Nmi.LiveServiced w e (raiseSignal (sig k) b) u c o ∧
    u.external = (input e (raiseSignal (sig k) b)).external

def Checked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun j x y r => SlotModel.Checked w e sig j x y r ∨ Control w e sig j x y r

theorem Checked.replay (h : Checked w e sig k b c o)
    (interrupt : SlotModel.Interruption w e sig k b c o → BootPair.ModelReplay w e sig k b) :
    BootPair.ModelReplay w e sig k b := by
  rcases h with (pause | ⟨op,step⟩) | ctl
  · exact interrupt pause
  · exact BootPair.ModelReplay.slot step.before step.clear step.site rfl step.guard
  · exact ctl.replay

omit [Kernel.Proofs.NetworkConfig] in
theorem control_tracked (hw : valid w)
    (svc : Nmi.LiveServiced w e (raiseSignal (sig k) b) t c o)
    (bus : t.external = (input e (raiseSignal (sig k) b)).external)
    (blocking : t.Event_Blocked = (raiseSignal (sig k) b).cpu.Event_Blocked)
    (ev : t.Current_Event = (raiseSignal (sig k) b).cpu.Current_Event) :
    Live.Tracked w e sig k b c o ∧ Resume.Carries sig k b c ∧
      Frame Inputs b.cpu.external c.cpu.external := by
  have rf := raised_fields (sig k) b
  have mem := rf.2.2.2.2.1
  have edge : Edge e sig k b c o := svc.exactStep
  refine ⟨⟨svc.safe,svc.privateStep,svc.noMmio,svc.quiet,svc.uart,?_,svc.precise,
    edge.timing.2.2.1,?_⟩,?_,?_⟩
  · rw [← mem]
    apply svc.fixedFrame hw
    rw [bus]
    exact .refl _
  · intro del
    have same : c.cpu.Event_Blocked = b.cpu.Event_Blocked :=
      (congrArg (·.Event_Blocked) svc.cpu).trans (blocking.trans rf.2.2.2.2.2.2.2.2.1)
    have flag := del.2
    rw [same,del.1] at flag
    contradiction
  · intro pending
    unfold Resume.Pending at pending
    rw [svc.cpu] at pending
    exact ev.symm.trans pending
  · have fr := svc.frame.mono (Q := Inputs) fun _ hp => (Inputs.stable hw hp).2
    rw [bus] at fr
    rw [← mem]
    exact fr

omit [Kernel.Proofs.NetworkConfig] in
private theorem base_perturb (q : BusCpu) (gs : Bool) (v : Addr)
    (st : UInt8) (m : Ram) (older : Events) :
    afterBase gs v (UserInstr.perturb q st m older) =
      UserInstr.perturb (afterBase gs v q) st m older := by
  cases gs <;> simp only [afterBase,writeBase,PrepMsr.prepared,UserInstr.perturb,UserInstr.swap,
    finishStep,afterFetches,beforeFetch,resetStepFields,Bool.false_eq_true,↓reduceIte]

omit [Kernel.Proofs.NetworkConfig] in
private theorem base_replayed (q : BusCpu) (gs : Bool) (v : Addr)
    (st : UInt8) (m : Ram) (older : Events) (fr : AgreeOn (BootPair.regular w) m q.external.ram) :
    BootPair.Replayed w older m (afterBase gs v q) (afterBase gs v (UserInstr.perturb q st m older)) := by
  rw [base_perturb]
  have bus : (afterBase gs v q).external = q.external := by cases gs <;> rfl
  refine ⟨rfl,rfl,rfl,?_,fun _ _ => rfl⟩
  change AgreeOn (BootPair.regular w) m (afterBase gs v q).external.ram
  rw [bus]
  exact fr

theorem BaseAt.reexec (h : BaseAt a gs v) (ready : SlotModel.Ready w e a)
    (clear : ¬Resume.Pending a) : BootPair.Reexec w e a (afterBase gs v (input e a)) := by
  letI : Bindings := bindAt e a
  intro older m st fr
  have same := BootPair.regularFrame (y := a) ready.world fr
  have alt := (ready.cpuInput clear).perturbed st older same
  refine ⟨afterBase gs v (UserInstr.perturb (input e a) st m older),?_,
    base_replayed (input e a) gs v st m older fr⟩
  exact base_step (sb := e.staticBindings) (tsc := a.tsc) alt h.site ready.vmx h.index h.data h.low

omit [Kernel.Proofs.NetworkConfig] in
theorem BaseAt.transfer (h : BaseAt b gs v) (mt : Matches (view b) (view a)) : BaseAt a gs v := by
  have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
  have eq : a.cpu.GPR = b.cpu.GPR := mt.regs
  exact ⟨ip.symm ▸ h.site,by rw [eq,h.index],by rw [eq,h.data],h.low⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem BaseAt.kept (h : SlotModel.Segments a)
    (svc : Nmi.LiveServiced w e a (afterBase gs v (input e a)) c o)
    (fr : Frame Inputs a.cpu.external c.cpu.external) :
    SlotModel.Segments c ∧ SlotModel.Kept a c := by
  refine ⟨h.transfer ?_ ?_,?_,fr.mono fun _ hp => Direct.Inputs.tables hp.1⟩
  · rw [svc.cpu]; cases gs <;> rfl
  · rw [svc.cpu]; cases gs <;> rfl
  · rw [svc.cpu]
    cases gs <;> exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.Schedule
