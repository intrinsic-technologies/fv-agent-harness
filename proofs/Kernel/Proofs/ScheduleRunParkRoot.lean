import Kernel.Proofs.ScheduleRunParkCarry
import Kernel.Proofs.RunGuardRecurringRejectCode
import Kernel.Proofs.UserFaultCheckedSwitchRich
import Kernel.Proofs.RunServiceSwitch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Schedule (TrapSwitchCheck)
open SlotModel.FaultDispatch.PrepCleanup (RootRich)
open SysTransition (kernelCode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {u dest : Option (Fin 16)} {ret : Addr} {k l : Nat}
  {flag target : Bool} {o : StepObs}

theorem parkRootPrior (step : TrapSwitchCheck w e sig dest k x y o)
    (edge : Edge e sig k x y o) : UserRun.Prior sig (k+1) y := by
  rcases step with trap | sw
  · exact trap.prior
  obtain ⟨z,_,other,_,carry⟩ := Schedule.switch_action (i := dest)
    sw.control.ready sw.control.clear sw.pc sw.src sw.target
  have eq := (PlatformStepResult.next.inj (edge.symm.trans other)).1
  subst z
  exact UserRun.Prior.clear fun pending => sw.control.clear (carry pending)

theorem parkRootDevice (hw : valid w) (step : TrapSwitchCheck w e sig dest k x y o)
    (stores : RunMac.BeforeStore e (raiseSignal (sig k) x)) :
    RunService.GuardedCpu w e sig k x y o := by
  refine ⟨.trapSwitch step,?_,step.replays,stores.skip.flag⟩
  rcases step with trap | sw
  · exact .trap hw trap
  exact .empty sw.log sw.control.stores

theorem parkRootTables (path : Span e sig (TrapSwitchCheck w e sig dest) k x l y) :
    UserRun.TableFrame x y := by
  refine path.fold (fun _ c => UserRun.TableFrame x c) (Frame.refl _) ?_
  intro j a c r prev _ step
  apply prev.trans
  rcases step with trap | sw
  · exact trap.descriptors
  exact UserRun.TableFrame.stable sw.ready.world sw.stable

theorem parkRootMemory (hw : valid w) (path : Span e sig (TrapSwitchCheck w e sig dest) k x l y)
    (mem : UserRun.UserMemory x.cpu.external) (ready : SlotModel.Ready w e y)
    (back : UserRun.TrapBacked y.cpu.external) (fr : Frame ParkOutside x.cpu.external y.cpu.external) :
    UserRun.UserMemory y.cpu.external := by
  have tables : Frame BootPT.area x.cpu.external y.cpu.external :=
    (ParkOutside.peer fr 0).held.mono fun _ hp => .inl hp
  refine ⟨mem.holes.frame (tables.mono fun _ hp => hp.area),
    mem.installed.frame (parkRootTables path).fields,back,ready.backed,fun v => ?_⟩
  refine path.fold (fun _ c => UserRun.SlotBacked c.cpu.external v) (mem.slots v) ?_
  intro j a c r prev _ step
  apply prev.frame
  rcases step with trap | sw
  · exact trap.slot hw v
  exact sw.stable.mono fun p hp => (SlotModel.NanoTime.slot_outside hw v p hp).1

theorem ParkFacts.rootSpan (h : ParkFacts w e sig b u ret flag k x)
    (path : Span e sig (RootRich w e sig dest) k x l y)
    (ready : SlotModel.Ready w e y) (back : UserRun.TrapBacked y.cpu.external)
    (seg : SlotModel.Trap.Segments y) (data : SlotModel.DataKept x y)
    (cache : SlotModel.Trap.Caches x y) (sys : UserState.System y.cpu)
    (cr3 : y.cpu.CR3 = Schedule.root (if target then some 0 else u))
    (fr : Frame ParkOutside x.cpu.external y.cpu.external)
    (mx : FxState.ValidMXCSR x.cpu.MXCSR → FxState.ValidMXCSR y.cpu.MXCSR) :
    ParkFacts w e sig b u ret target l y := by
  have log := path.map (Q := TrapSwitchCheck w e sig dest) fun _ _ _ _ _ hit => hit.1.1.1
  have mem := parkRootMemory h.boot.1 log h.common.memory ready back fr
  have prior := log.fold (UserRun.Prior sig) h.prior
    fun _ _ _ _ _ edge hit => parkRootPrior hit edge
  have dma := log.fold (fun _ c => FlowCert.DmaBacked c.cpu.external) h.resources.dma
    fun _ _ _ _ prev edge hit => RunService.replay_aperture edge hit.replays prev
  have io := h.resources.io.keep ((ParkOutside.records fr).mono fun _ hp => hp.records)
    (fun p _ old => log.fold (fun _ c => (peek c.cpu.external p).isSome) old
      fun _ _ _ _ prev edge hit => SlotModel.HighCert.replayPresent edge hit.replays p prev)
  refine h.carry (P := fun j a c r => Schedule.RootStep w e sig dest j a c r ∧
    Frame Registry.PC.Journal.kept a.cpu.external c.cpu.external ∧
    RunMac.BeforeStore e (raiseSignal (sig j) a)) path
    (fun hit => ⟨hit.1.1.run,parkRootDevice h.boot.1 hit.1.1 hit.2.2,
      hit.2.1.mono (fun _ hp => .inl hp),hit.2.1.mono (fun _ hp => .inr hp)⟩)
    ready seg ?_ cr3 sys data fr prior mx (parkRootTables log) mem ⟨io,dma⟩
  rcases h.origin with ⟨src,ker⟩ | ⟨none,fault,ctx⟩
  · refine .inl ⟨src,?_,cache.ss ker.ss,data.segments ker.data⟩
    refine log.fold (fun _ c => kernelCode c.cpu.CS) ker.cs ?_
    intro j a c r old _ step
    rcases step with trap | sw
    · exact rejectTrapCode trap old
    rw [sw.cs]
    exact old
  have image := ready.image h.image ((ParkOutside.peer fr 0).held.mono fun _ hp => .inl hp)
  exact .inr ⟨none,fault,ready,back,cache.cs ctx.cs,(cache.stack ctx.ss).symm ▸ ctx.ss,
    cache.nonCode ctx.ss ctx.nonCode,cache.flatStack ctx.ss ctx.flatStack,data.segments ctx.data,
    sys,image,mem.holes,by rw [data.debugctl,h.off]⟩

end Kernel.Proofs.Direct.RunGuardCold
