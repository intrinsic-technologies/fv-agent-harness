import Kernel.Proofs.ScheduleRunParkWakeFrame
import Kernel.Proofs.UserFaultRolesCut
import Kernel.Proofs.FlowCertAssemblyRestCases
import Kernel.Proofs.ScheduleRunParkCarry
import Kernel.Proofs.UserFaultCheckedSwitch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedRest UserResources)
open SlotModel.Schedule (stateWord wakeRam wake_outside resourceCleanup)
open SlotModel.FaultDispatch (CleanupStep rootStepChecked)
open SysTransition (kernelCode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {u : Option (Fin 16)} {ret r : Addr}
  {k l : Nat} {v : Fin 16} {o : StepObs}

def ParkWake.Tick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun j a c obs => SlotModel.Trap.Checked w e sig j a c obs ∧ RunControl a ∧
    RunMac.BeforeStore e (raiseSignal (sig j) a) ∧ ProcessRun.RoleStep a c ∧
    Frame Registry.fileBytes a.cpu.external c.cpu.external ∧ Registry.PC.skip a

theorem ParkWake.rest (step : ParkWake.Tick w e sig k x y o) :
    CheckedRest w e sig b k x y o :=
  ⟨rootStepChecked (i := none) ⟨.inl step.1,step.2.1⟩,
    .quiet step.2.2.1 (RunService.QuietCpu.trap step.1).empty⟩

theorem ParkWake.resources (h : UserResources w x) (hw : valid w)
    (path : Span e sig (CleanupStep w e sig) k x l y) (ready : SlotModel.Ready w e y)
    (wait : stateWord x.cpu.external v = 2)
    (fr : Frame Inputs (wakeRam x.cpu.external v r) y.cpu.external) :
    UserResources w y := by
  have outside := wake_outside fr
  obtain ⟨io,dma⟩ := resourceCleanup hw h.io h.dma path
  refine h.transfer (h.tables.of_present (ParkWake.tables outside) ready.present) io
    (outside.mono ?_) dma ?_ ?_
  · intro p hp
    unfold Window at hp
    exact ParkWake.low v (by omega) (by omega)
  · intro i now
    exact .inl ⟨(ParkWake.live fr wait i).mp now,
      outside.load (n := 32) (ParkWake.field v i (off := 724) (by decide) (by decide))⟩
  intro i now
  apply (h.brk i ((ParkWake.live fr wait i).mp now)).frame
  apply outside.mono
  intro p hp
  have := SlotModel.SysTransition.rax_nat v
  have := ProcessRun.field_nat v (off := 688) (by decide)
  unfold UserAlloc.brkArea Window at hp
  refine ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩
  unfold Window
  by_cases eq : i.val = v.val <;> omega

theorem ParkFacts.woken (h : ParkFacts w e sig b u ret false k x)
    (path : Span e sig (ParkWake.Tick w e sig) k x l y)
    (ready : SlotModel.Ready w e y) (back : UserRun.TrapBacked y.cpu.external)
    (seg : SlotModel.Trap.Segments y) (kept : SlotModel.Kept x y) (data : SlotModel.DataKept x y)
    (cache : SlotModel.Trap.Caches x y) (mx : y.cpu.MXCSR = x.cpu.MXCSR)
    (wait : stateWord x.cpu.external v = 2)
    (fr : Frame Inputs (wakeRam x.cpu.external v r) y.cpu.external) :
    ParkFacts w e sig b u ret false l y := by
  have outside := wake_outside fr
  have log := path.map (Q := SlotModel.Trap.Checked w e sig) fun _ _ _ _ _ hit => hit.1
  have clean := log.map (Q := CleanupStep w e sig) fun _ _ _ _ _ hit => CleanupStep.trap hit
  have edges := clean.map (Q := RunEdge w e sig) fun _ _ _ _ _ hit => hit.run
  have mem := SlotModel.Trap.Checked.memory log h.ready ready kept h.common.memory back
  have img := ready.image h.image (ParkWake.boot outside)
  have sys := h.system.transfer kept.regs
  obtain ⟨cov,atY,_⟩ := path.traced h.actual h.covered
  obtain ⟨dev,reg⟩ := h.common.device.guarded h.boot h.covered
    (path.map fun _ _ _ _ _ hit => RunService.GuardedCpu.cleanup h.boot.1
      (CleanupStep.trap hit.1) hit.2.2.1.skip.flag) (ParkWake.driver outside) h.registered
  have roles := SlotModel.FaultDispatch.RolesCut.span_roles path h.actual h.covered
    (fun hit _ => ⟨hit.2.2.2.1,hit.2.2.2.2.2⟩) h.common.roles
  have files := path.fold (fun _ c => Frame Registry.fileBytes x.cpu.external c.cpu.external)
    (.refl _) fun _ _ _ _ prev _ hit => prev.trans hit.2.2.2.2.1
  obtain ⟨fds,bal,ends,same⟩ := FsRun.file_fields h.common.files h.common.balanced h.common.ends
    files ready.present
  obtain ⟨owners,ch⟩ := h.common.channels
  have channels := FsRun.Channels.of_span ch h.seen h.actual h.covered path
    (fun _ _ _ _ hit => .of_frame hit.2.2.2.2.2 hit.2.2.2.2.1) same
    (fun i now => (ParkWake.live fr wait i).mp now) roles
  have fixL := ProcessDescriptors.Fixed.of_spanC h.common.fixed h.seen h.actual h.covered path
    (fun _ _ _ _ hit => ⟨.of_frame hit.2.2.2.2.2 hit.2.2.2.2.1,hit.1.priv.1⟩) same
    (fun i now => (ParkWake.live fr wait i).mp now) roles
  obtain ⟨t,tle,cpl⟩ := h.seen
  refine ⟨h.boot,cov,atY,h.edges.trans edges,⟨t,Nat.le_trans tle (SlotModel.FaultDispatch.RolesCut.span_le path),cpl⟩,
    ready,back,seg,?_,kept.root.trans h.cr3,ParkWake.restore outside h.root img,
    h.ownedAfter y.cpu.external (ParkWake.owned outside) ?_,?_,sys,img,?_,
    h.data.transfer data.ds data.es data.fs data.gs,CleanupStep.priorBlock clean h.prior,
    fun i eq => by rw [mx]; exact h.mxcsr i eq,reg,
    ⟨roles,⟨owners,channels⟩,fds,bal,ends,h.common.tables.trans (CleanupStep.tables clean),mem,dev,fixL⟩,
    ParkWake.resources h.resources h.boot.1 clean ready wait fr,?_,?_⟩
  · rcases h.origin with ⟨src,ker⟩ | ⟨none,fault,ctx⟩
    · refine .inl ⟨src,?_,cache.ss ker.ss,data.segments ker.data⟩
      exact log.fold (fun _ c => kernelCode c.cpu.CS) ker.cs
        fun _ _ _ _ old _ step => rejectTrapCode step old
    exact .inr ⟨none,fault,ready,back,cache.cs ctx.cs,(cache.stack ctx.ss).symm ▸ ctx.ss,
      cache.nonCode ctx.ss ctx.nonCode,cache.flatStack ctx.ss ctx.flatStack,data.segments ctx.data,
      sys,img,mem.holes,by rw [data.debugctl,h.off]⟩
  · intro i _ run
    have ne : i ≠ v := by
      intro eq
      subst i
      exact absurd (run.symm.trans wait) (by decide)
    exact (ParkWake.other outside ne).state.trans run
  · intro i eq
    obtain ⟨active,guarded⟩ := h.active i eq
    refine ⟨(ParkWake.live fr wait i).mpr active,?_⟩
    intro word
    have reply := guarded ((ParkWake.owned outside).symm.trans word)
    by_cases sameSlot : i = v
    · subst i
      exact ParkWake.reply fr reply
    exact reply.frame (ParkWake.other outside sameSlot).held
  · rw [data.debugctl]
    exact h.off
  · exact edges.fold (fun _ a => restricted w a.cpu.external) h.available
      (fun _ _ _ _ prev _ hit => prev.frame (hit.frame.mono fun _ hp => .inr (.inr hp)))
  intro i now
  obtain ⟨image,status⟩ := h.peers i ((ParkWake.live fr wait i).mp now)
  refine ⟨ParkWake.image outside image,?_⟩
  by_cases sameSlot : i = v
  · subst i
    exact .saved (ParkWake.run fr) (ParkWake.reply fr (h.blockedFacts wait).2.1)
  exact status.frame (ParkWake.other outside sameSlot)

end Kernel.Proofs.Direct.RunGuardCold
