import Kernel.Proofs.UserFaultSurvivorRestorePoint
import Kernel.Proofs.UserFaultSurvivorLoad
import Kernel.Proofs.RoleLoaderFaultFresh
import Kernel.Proofs.SysTransitionJournal
import Kernel.Proofs.SysTransitionTrapResume

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Direct
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

registry_journal SlotModel.SysTransition.FaultSelection.reload

end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SysTransition.FromTrap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel (Kept DataKept ReturnView Returned memoryStable)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {i : Fin 16} {x : View} {f : Addr}

structure SysretTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16)
    (f : Addr) (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  step : ResumeStep w e sig i f k a c o
  control : RunControl a
  kept : Frame Registry.PC.Journal.kept a.cpu.external c.cpu.external
  skip : Registry.PC.skip a

theorem SysretTick.checked {a c : PlatformState} {o : StepObs} (s : SysretTick w e sig i f k a c o)
    (base : PlatformState) : Assembly.Slice.CheckedTick w e sig base k a c o :=
  ⟨⟨s.step.priv,s.control,RunEdge.live s.step.live,s.step.modelReplay,.inl s.step.live.uart⟩,
    KeyHandoff.resume_step s.step⟩

theorem Context.sysretTickPlan (ctx : Context b) (he : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (system : UserState.System b.cpu)
    (image : UserState.Image b.cpu.external)
    (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 i) (memory : UserRun.UserMemory b.cpu.external)
    (off : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0) (v : ReturnView x f)
    (mt : Matches x (view b)) :
    Resume.PlanCost e sig (SysretTick w e sig i f) 1 k b (fun _ c => Returned w b i x f c) := by
  have pc : b.cpu.RIP = 0x207159 := mt.pc.trans v.pc
  have text : inText b.cpu.RIP := by
    rw [pc]
    exact encoded_sysret.1
  have no : Registry.PC.skip b := by
    unfold Registry.PC.skip
    rw [pc]
    decide
  refine SlotModel.Trap.afterPausesControl (SlotModel.Trap.handler he) h memory.trap ctx.segments
    text no (fun _ _ _ _ _ pause ctl skip =>
      ⟨.pause pause,ctl,SlotModel.FaultDispatch.PrepCleanup.pauseKept pause,skip⟩) ?_
  intro j a _ path ha _ _ kept data caches m hf clear
  have mx := path.fold (fun _ t => t.cpu.MXCSR = b.cpu.MXCSR) rfl
    (fun _ _ _ _ eq _ p => p.mxcsr.trans eq)
  have pt : Frame BootPT.area b.cpu.external a.cpu.external :=
    m.ordinary.mem.mono fun _ hp => Direct.Inputs.tables hp
  have state := ctx.transfer caches data
  have q := state.returnAt ha clear (system.transfer kept.regs) (ha.image image pt)
    (kept.root.trans root) v (mt.trans m.ordinary)
  have apc : a.cpu.RIP = 0x207159 := m.ordinary.pc.trans pc
  have aSkip : Registry.PC.skip a := by
    unfold Registry.PC.skip
    rw [apc]
    decide
  have st : Frame (Resume.StableByte w) a.cpu.external
      (resumed e (raiseSignal (sig j) a)).cpu.external := by
    rw [← (raised_fields (sig j) a).2.2.2.2.1]
    exact q.serviced.frame.mono fun _ hp => hp.2
  exact ⟨_,_,q.serviced.exactStep,⟨.sysret ha q,⟨fun _ => apc.symm ▸ encoded_sysret.1,ha.masked⟩,
      st.mono fun _ hp => Direct.Inputs.stable ha.world (Registry.PC.Journal.kept_input hp),aSkip⟩,
    q.returned state memory data mx off hf (mt.trans m.ordinary),fun p => p⟩

theorem sysretUser (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Trap.Selected w e i b)
    (ctx : Context b) (v : ReturnView x f) (mt : Matches x (view b))
    (data : UserAccess.OrdinaryData b.cpu) (mx : FxState.ValidMXCSR b.cpu.MXCSR)
    (prior : UserRun.Prior sig k b) (gdt : WordAt b.cpu.external 0x1200018 0x00cf13000000ffff) :
    Resume.PlanCost e sig (SysretTick w e sig i f) 1 k b (fun j c =>
      Returned w b i x f c ∧ UserRun.AtUser w sig j i c) := by
  have p := ctx.sysretTickPlan (sig := sig) (k := k) he sel.ready sel.system sel.image sel.root
    sel.memory sel.off v mt
  apply p.history.weaken
  rintro j c ⟨path,_,out⟩
  refine ⟨out,out.ready data,out.conditions sel.ready.world mx ?_ gdt⟩
  exact path.fold (UserRun.Prior sig) prior fun _ _ _ _ prev _ step =>
    SlotModel.SysTransition.TrapExitStep.prior (.inr step.step) prev

end Kernel.Proofs.Direct.SysTransition.FromTrap

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (modeAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (CanResume FastResult ExitRecord procWord Reloaded)
open Kernel.Proofs.Direct.SysTransition.FromTrap (SysretTick sysretUser)
open Kernel.Proofs.Direct.UserRun (UserMemory)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {l j : Nat}
  {b f a c : PlatformState} {v : Fin 16} {fs ret : Addr} {o : StepObs}

def SavedStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (v : Fin 16)
    (fw : Addr) : Check := fun j a c o =>
  PrepCleanup.RichStep w e sig j a c o ∨ SysretTick w e sig v fw j a c o ∨
    ExitRecord w e sig v fw j a c o

theorem SavedStep.checked {fw : Addr} (h : SavedStep w e sig v fw j a c o) (base : PlatformState) :
    Assembly.Slice.CheckedTick w e sig base j a c o := by
  rcases h with r | s | x
  · exact dispatchCheckedTick r.1.1.1 r.1.1.2
  · exact s.checked base
  · exact ⟨x.tick base,KeyHandoff.exit_step x.1.1⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
