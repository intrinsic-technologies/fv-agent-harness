import Kernel.Proofs.ProcessForkAt
import Kernel.Proofs.ProcessForkPrep
import Kernel.Proofs.AssemblyLiveReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
open SlotModel.SysTransition (IssuedCall PidStep)
open SlotModel.SysTransition.Driver
open SlotModel.ProcessRun (ForkAtTarget fork_counter pidFull fork_dma)
open SlotModel.ProcessRun.Family (FStep ForkWithTrapWords LStep)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Kernel.Proofs.FileDriver.Kernel.Proofs.Direct.SlotModel.ProcessRun.ForkFramed (fork_route)
open Kernel.Proofs.ForkPrep.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family (journalLeaf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j n h : Nat}
  {b x : PlatformState} {p : Fin 16} {ip : Addr}

abbrev ForkChecked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (p : Fin 16) := Prior (SlotModel.ProcessRun.Family.ForkRunL w e sig b p)

abbrev ForkPrior := Prior (fun _ _ _ _ => True)

theorem forkEntryPlan (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip) (nr : regRax (traceWith e sig b j).cpu = 22) :
    Resume.PrefixPlan e sig (ForkChecked w e sig b p) (j+1) (traceWith e sig b (j+1))
      (ForkEntryAt w e sig b j p ip) := by
  obtain ⟨_,_,first⟩ := entry call
  apply (first.history.toPrefix.map (Q := ForkChecked w e sig b p)
    (fun _ _ _ _ _ s => ⟨.inl (.inl (.inl s.1)),
      (SlotModel.TrapLanding.Debug.Physical.priv s.1.1.1.1.1.1).1,s.2.2⟩)).bind
  rintro k a ⟨path,_,src⟩
  have pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a :=
    path.map fun _ _ _ _ _ hit => .inl hit.1.1.1
  have start := BootLayout.resourceIssued ent.src.resources.io ent.src.resources.dma call
  have dma := (BootLayout.resourcePidSpan call.call.landed.world start.1 start.2 pre).2
  obtain ⟨_,ch⟩ := ent.src.user.system.channels
  have roles := (call.pidRegistry pre ch).1
  have plan := Framed.FilePC.follow (k := k) (sig := sig) call.env src.selected
    (fork_route src.origin nr) (.refl _)
  apply (plan.history.toPrefix.map (Q := ForkChecked w e sig b p)
    (fun _ _ _ _ _ s => ⟨.inl (.inl (.inr s.1)),s.1.1.1.1.request.kernel.priv.1,s.2.2⟩)).weaken
  rintro l d ⟨steps,_,sel,_,data,u,out,mt⟩
  have span := Framed.Step.path (steps.map fun _ _ _ _ _ t => t.1)
  obtain ⟨atFork,frame,words⟩ := out.serviced src.origin mt
  obtain ⟨cov,eq,_⟩ := span.traced src.state src.covered
  refine ⟨⟨k,a,pre,src,span.map fun _ _ _ _ _ s => .inl s⟩,
    ⟨eq,cov,sel,SlotModel.SysTransition.History.Step.roles span src.state src.covered roles,
      atFork,SlotModel.SysTransition.History.Step.conditions span src.conditions sel.ready sel.kernel,
      frame.fromInputs src.frame, fork_dma dma (SlotModel.SysTransition.RequestStep.path
        (SlotModel.SysTransition.History.Step.path span))⟩,?_,data.ordinary src.data⟩
  intro t ht
  have word := words t ht
  rw [show (view a).regs = (view (traceWith e sig b (j+1))).regs from src.regs] at word
  exact word

def ForkFound (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (p : Fin 16) (ip : Addr) : Resume.Post := fun l d =>
  ∃ h x y, ForkEntryAt w e sig b j p ip h x ∧ Span e sig (FStep w e sig) h x l d ∧
    ForkAtTarget (view x).regs x.cpu.external p y ∧ y.pc ≠ 0x2015cb ∧ Matches y (view d) ∧
    SlotModel.Selected w e p d ∧ SlotModel.Kept x d ∧ SlotModel.DataKept x d ∧ d.cpu.MXCSR = x.cpu.MXCSR

theorem forkScanPlan (here : ForkEntryAt w e sig b j p ip h x)
    (he : EnvValid c6iMetalLayout e) (can : field (traceWith e sig b j) p lm.procCanForkOff ≠ 0)
    (space : ¬ pidFull (traceWith e sig b j).cpu.external) :
    Resume.PrefixPlan e sig (ForkChecked w e sig b p) h x (fun t d =>
      ForkExhaustedAt w e sig b j p ip t d ∨ ForkFound w e sig b j p ip t d) := by
  have fa := here.2
  have rolesF : Frame RoleBytes (traceWith e sig b j).cpu.external x.cpu.external :=
    fa.frame.guards.mono fun _ hp => .inr hp
  have can' : memLoad x.cpu.external (fieldAddr p 712) 32 ≠ 0 := by
    rw [rolesF.load (n := 32) (role_inside p (off := 712) (by decide) (by decide)),
      field_load (traceWith e sig b j) p (off := 712) (by decide)]
    intro z
    exact can (UInt32.toBitVec_inj.mp (z.trans rfl))
  have space' : ¬pidFull x.cpu.external := by
    unfold pidFull
    rw [fork_counter fa.frame]
    exact space
  have cert := Kernel.Proofs.ForkPrep.Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.ProcessRun.ForkEntry.search
    fa.entry can' space'
  have plan := journalLeaf (k := h) (sig := sig) fa.selected he cert (.refl _) fun _ r => by
    rw [r.ram]
    exact SlotModel.ProcessRun.source_tables (SlotModel.ProcessRun.source_stack p _ _)
  apply (plan.toPrefix.map (Q := ForkChecked w e sig b p)
    (fun _ _ _ _ _ s => ⟨.inl (.inr s.1),s.1.1.1.kernel.priv.1,s.2⟩)).bind
  rintro l a ⟨path,_,sa,keep,data,mx,y,target,mt⟩
  have steps := path.map (Q := FStep w e sig) fun _ _ _ _ _ s => s.fstep
  by_cases ex : y.pc = 0x2015cb
  · have fail := Kernel.Proofs.ForkPrep.Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.ProcessRun.ForkAtTarget.exhausted
      target ex
    have tail := journalLeaf (k := l) (sig := sig) sa he fail mt fun _ out => by
      rw [out.ram,target.ram]
      exact Frame.refl _
    apply (tail.toPrefix.map (Q := ForkChecked w e sig b p)
      (fun _ _ _ _ _ s => ⟨.inl (.inr s.1),s.1.1.1.kernel.priv.1,s.2⟩)).weaken
    rintro t d ⟨more,_,sd,kd,dd,mxd,z,out,md⟩
    exact .inl ⟨h,x,here,steps.trans (more.map fun _ _ _ _ _ s => s.fstep),
      sd,keep.trans kd,data.trans dd,mxd.trans mx,z,out,md⟩
  · exact .here (.inr ⟨h,x,y,here,steps,target,ex,mt,sa,keep,data,mx⟩)

end Kernel.Proofs.Direct.ProcessFiles
