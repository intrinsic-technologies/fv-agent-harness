import Kernel.Proofs.FamilyExecCommitSegments

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry (ChannelState)
open Kernel.Proofs.Direct.SlotModel.Schedule (carry_prior)
open Direct.RunGuardCold (ParkInstallTick)
open Direct.RoleLoader (StackRegs)
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f : PlatformState} {k j n l t : Nat} {o : StepObs} {m : Ram} {ip : Addr}

theorem ExecKernelVisit.segmentAdvance (v : ExecKernelVisit w e sig b i j a t d)
    (hb : Booted pin w e b) (path : Span e sig (ExecSegmentTick w e sig) t d l f)
    (out : ExecSegBack w e i d f) (prior : UserRun.Prior sig l f) :
    ExecKernelVisit w e sig b i j a l f := by
  have sel := out.selected path v.selected
  obtain ⟨cov,eq,_⟩ := path.traced v.state v.covered
  have desc := path.fold (fun _ z => UserRun.TableFrame d z) (Frame.refl _)
    fun _ _ _ _ old _ s => old.trans s.1.1.1.launch.tables
  have mx := ParkInstallTick.mxcsr path v.conditions.mxcsr
  have cond : UserRun.Conditions w sig l f :=
    ⟨⟨sel.ready.present,sel.ready.precise⟩,⟨by rw [sel.kernel.ss]; rfl,by rw [sel.kernel.ss]; rfl,
      mx⟩,prior,desc.gdt v.conditions.gdt⟩
  have guarded := path.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ _ s =>
    RunService.GuardedCpu.start hb.1 s.1.1.1.toStartCheck s.1.1.2.safe
  have fr : Frame ExecResetBase d.cpu.external f.cpu.external :=
    out.frame.mono fun _ hp => hp.input
  obtain ⟨dev,reg⟩ := v.common.device.guarded hb v.covered guarded
    (fr.mono fun _ hp => .inr (.inr (.inl hp))) v.registered
  obtain ⟨owner,ch⟩ := v.common.channels
  have ch0 : ChannelState (traceWith e sig b) t owner := ⟨v.seen,v.common.roles,ch⟩
  have ch1 := ch0.framed v.state v.covered (ParkInstallTick.log path)
    (fun s => ⟨s.2.roles,s.2.files⟩)
  have fixV := ProcessDescriptors.Fixed.framed v.common.fixed v.seen v.state v.covered (ParkInstallTick.log path)
    (fun s => ⟨s.2.roles,s.2.files⟩)
  have tables : Frame Direct.FsRun.TableBytes d.cpu.external f.cpu.external :=
    out.frame.mono fun _ hp => hp.records.input
  have rt := v.resources.tables.of_present tables sel.ready.present
  have layout : Frame DwordCompare.Write.layoutByte d.cpu.external f.cpu.external :=
    fr.mono fun _ hp => .inl (by have := hp.bounds; unfold Window; omega)
  have io := v.resources.io.keep layout (fun p _ pres =>
    guarded.fold (fun _ z => (peek z.cpu.external p).isSome) pres
      fun _ _ _ _ old edge s => HighCert.replayPresent edge s.log p old)
  have dma := guarded.fold (fun _ z => FlowCert.DmaBacked z.cpu.external) v.resources.dma
    fun _ _ _ _ old edge s => RunService.replay_aperture edge s.log old
  have brk : ExecBreaks d.cpu.external f.cpu.external := fun u =>
    .inl (out.frame.mono fun _ hp => ExecHeader.input (.resource (.inr ⟨u,.inr (.inr hp)⟩)))
  have checked := v.checked.trans (path.map fun _ _ _ _ edge s =>
    (ExecSegmentTick.strong s edge b).1.1)
  exact ⟨checked,cov,eq,ch1.seen,sel,out.ordinary,cond,
    ⟨ch1.roles,⟨owner,ch1.channels⟩,rt.files,rt.balanced,rt.ends,
      v.common.tables.trans desc,sel.memory,dev,fixV⟩,reg,execResetResources v.resources rt io dma fr brk⟩

structure ExecSegmented (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j : Nat) (a : PlatformState) (m : Ram)
    (l : Nat) (f : PlatformState) : Prop extends ExecRestoring w e sig b i j a m l f where
  pc : (view f).pc = 0x20185a
  regs : StackRegs i 0x123fe40 (view f)
  info : (view f).regs[15] = 0x123fea8
  fs : Get_Segment_Base f.cpu.FS = .ok 0
  gs : Get_Segment_Base f.cpu.GS = .ok 0

theorem ExecRestoring.segmentPlan (v : ExecRestoring w e sig b i j a m t d)
    (hb : Booted pin w e b) (call : ExecSegCall i (view d)) :
    Resume.PlanCost e sig (ExecSegmentTick w e sig) 15 t d
      (ExecSegmented w e sig b i j a m) := by
  have plan := execSegments (k := t) (sig := sig) hb.2.1 v.selected call
  apply (carry_prior plan.history v.conditions.prior).weaken
  rintro l f ⟨⟨path,_,out⟩,prior⟩
  have next := v.toExecKernelVisit.segmentAdvance hb path out prior
  have ctx := v.context.frame (out.frame.mono fun _ hp => execContextInput hp)
  have own : Schedule.owner f.cpu.external = 0xffffffff :=
    (out.frame.load (a := 0x20d1f8) (n := 32) (by direct_bounds)).trans v.unowned
  exact ⟨⟨next,ctx,own,v.frame.trans (out.frame.mono fun _ hp => hp.input)⟩,
    out.pc,out.regs,out.info,out.fs,out.gs⟩

def ExecRestoreTick (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Check := fun k c d o => ExecStackTick i w e sig k c d o ∨ ExecSegmentTick w e sig k c d o

theorem ExecRestoreTick.strong (h : ExecRestoreTick i w e sig k c d o)
    (edge : Edge e sig k c d o) (b : PlatformState) : StrongTick w e sig b k c d o :=
  h.elim (fun s => ExecStackTick.strong s b) fun s => ExecSegmentTick.strong s edge b

theorem ExecVectors.restorePlan (v : ExecVectors w e sig b i j a n t d)
    (cut : CommitEntry w e sig b k i ip j a) :
    Resume.PlanCost e sig (ExecRestoreTick i w e sig) (execResetCost + (7 + 15)) t d
      (ExecSegmented w e sig b i j a d.cpu.external) := by
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have reset := (v.resetPlan cut).map (Q := ExecRestoreTick i w e sig) fun _ _ _ _ _ s => .inl s
  refine reset.bind (m := 7 + 15) fun idx => ?_
  have call := (idx.ownerPlan v cut).map (Q := ExecRestoreTick i w e sig) fun _ _ _ _ _ s => .inl s
  refine call.bind (m := 15) ?_
  rintro _ _ ⟨state,entry⟩
  exact (state.segmentPlan here.boot entry).map fun _ _ _ _ _ s => .inr s

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
