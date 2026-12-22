import Kernel.Proofs.LoaderBoundaryPair
import Kernel.Proofs.BootContinuationPrefix
import Kernel.Proofs.ConsoleRunScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b c d : PlatformState} {o r : StepObs} {op : Form} {t : BusCpu} {eff : Effect}

namespace Issued
variable (issue : Issued e b t eff)
include issue

omit [Kernel.Proofs.NetworkConfig] in
theorem ram : t.external.ram = eff.write.ram b.cpu.external := by
  rw [issue.raw.bus,Write.projection]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem frame : Frame (fun p => ¬ Workspace p) b.cpu.external t.external.ram := by
  rw [issue.ram]
  exact issue.allowed.keep _

theorem service (h : Ready w e b) :
    Nmi.LiveServiced w e b t (complete e b t).1 (complete e b t).2 := by
  have hw := h.cpu.world
  have priv : t.CPL = 0 := Eq.trans (congrArg (·.CPL) issue.raw.fixed) h.cpu.core.priv
  have cs : b.cpu.CS = kcs := h.cpu.core.cs
  have keep := issue.frame.mono (Q := NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) fun _ => Workspace.device hw
  obtain ⟨frame,tail,post⟩ := Service.precise (e := e) (t := t) hw h.precise keep
  obtain ⟨rd,wr⟩ := issue.raw.port.empty
  have mmio := Service.precise_mmio (e := e) (t := t) hw h.precise keep
  have uart : t.external.writesRev = [] := by
    rw [issue.raw.bus,(issue.allowed.log _).2]
    rfl
  have step := issue.uniform
  exact ⟨step.1.retire,step.1.safe (by rw [cs]; rfl) (.inl priv),
    step.privateOfConfig hw h.dma h.bar step.1.retire,step.noMmio hw,⟨rd,wr,mmio⟩,
    congrArg List.reverse uart,rfl,rfl,rfl,rfl,rfl,frame,post,tail⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem result (hw : valid w) (svc : Nmi.LiveServiced w e b t c o) :
    Matches (eff.apply (view b)) (view c) := by
  refine ⟨Eq.trans (congrArg (·.RIP) svc.cpu) issue.raw.pc,
    Eq.trans (congrArg (·.GPR) svc.cpu) issue.raw.regs,
    Eq.trans (congrArg (·.RFLAGS) svc.cpu) issue.raw.flags,?_⟩
  change Frame Inputs (eff.write.ram b.cpu.external) c.cpu.external
  rw [← issue.ram]
  exact svc.frame.mono fun _ hp => (Inputs.stable hw hp).2

omit [Kernel.Proofs.NetworkConfig] in
theorem fixed (svc : Nmi.LiveServiced w e b t c o) : fixedPart c.cpu = fixedPart b.cpu := by
  rw [svc.cpu]
  exact issue.raw.fixed

theorem context (h : Ready w e b) (svc : Nmi.LiveServiced w e b t c o) :
    Nmi.ContextAt e c :=
  svc.context h.cpu.world (Nmi.Context.transfer (s := input e b) h.context issue.raw.fixed
    (issue.frame.mono fun _ => Workspace.descriptors)
    (h.context.backed.frame (issue.frame.mono fun _ => Workspace.scratch)))

theorem ready (h : Ready w e b) (svc : Nmi.LiveServiced w e b t c o) : Ready w e c := by
  have hw := h.cpu.world
  have eq := issue.fixed svc
  have ev : c.cpu.Current_Event = b.cpu.Current_Event := congrArg (·.Current_Event) eq
  have fi : interruptFlag c.cpu = interruptFlag b.cpu :=
    extractLsb'_rflags_of_fixedPart eq 9 (by decide) (by decide) (by decide)
  have present : Present c.cpu.external :=
    (h.present.write eff.write).frame (issue.result hw svc).mem
  refine ⟨⟨⟨hw,svc.immutable hw (h.cpu.code.frame (issue.frame.mono fun _ => Workspace.code)),
    present.direct,?_,?_,Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) eq) h.cpu.aet,
    fi.trans h.cpu.masked,Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) eq) h.cpu.free,
    Eq.trans (congrArg (·.VMX_Operation_Mode) eq) h.cpu.vmx,?_⟩,
    issue.context h svc,svc.precise,svc.dma h.dma,svc.bar h.bar⟩,present⟩
  · apply svc.atTime hw
    intro tick
    exact EntryCore.transferUsed (inst := mkStepBindings e.staticBindings tick) (t := t)
      (h.cpu.atTime tick) issue.raw.fixed (issue.frame.mono fun _ => Workspace.tables)
  · exact executionReady_of_fixedPart h.cpu.run
      (congrArg (fun s => {s with Current_Event := Asynchronous_Event_Type.No_Event}) eq)
  · rw [ev]
    exact h.cpu.event

end Issued

structure Checked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  tracked : Live.Tracked w e sig i b c o
  modelReplay : BootPair.ModelReplay w e sig i b
  staging : Console.StagingStep e (raiseSignal (sig i) b) c o
  ring : b.cpu.CPL = 0

theorem Checked.enter (h : Ready w e b) (trip : Nmi.LiveRoundTrip w e sig i b d c o r) :
    Checked w e sig i b d o :=
  let pause := Console.Pause.enter h.toReady trip
  ⟨pause.tracked,(BootPair.ModelReplay.liveInterrupt trip).1,pause.staging,pause.ring⟩

theorem Checked.leave (h : Ready w e b) (trip : Nmi.LiveRoundTrip w e sig i b d c o r) :
    Checked w e sig (i+1) d c r :=
  let pause := Console.Pause.leave h.toReady trip
  ⟨pause.tracked,(BootPair.ModelReplay.liveInterrupt trip).2,pause.staging,pause.ring⟩

theorem ordinary (h : Ready w e b) (clear : ¬ Resume.Pending (raiseSignal (sig i) b))
    (site : Site b.cpu.RIP op) (guard : op.guard (view b)) :
    ∃ c o, Edge e sig i b c o ∧ Checked w e sig i b c o ∧ Ready w e c ∧
      Matches ((op.eval (view b) (reading e sig op i b)).apply (view b)) (view c) ∧
      Resume.Carries sig i b c ∧ ∃ t,
        Issued e (raiseSignal (sig i) b) t (op.eval (view b) (reading e sig op i b)) ∧
        Nmi.LiveServiced w e (raiseSignal (sig i) b) t c o := by
  let a := raiseSignal (sig i) b
  have ha : Ready w e a := h.raise (sig i)
  have viewEq : view a = view b := view_raise (sig i) b
  have pc : a.cpu.RIP = b.cpu.RIP := congrArg View.pc viewEq
  obtain ⟨t,issue⟩ := ha.issue (op := op) clear (pc.symm ▸ site) (viewEq.symm ▸ guard)
  have time : a.tsc = b.tsc := (raised_fields (sig i) b).2.1
  rw [viewEq,time] at issue
  have svc := issue.service ha
  have post := issue.ready ha svc
  have res := issue.result h.cpu.world svc
  rw [viewEq] at res
  have edge : Edge e sig i b (complete e a t).1 (complete e a t).2 := svc.exactStep
  have ev : (complete e a t).1.cpu.Current_Event = a.cpu.Current_Event :=
    congrArg (·.Current_Event) (issue.fixed svc)
  refine ⟨_,_,edge,
    ⟨⟨svc.safe,svc.privateStep,svc.noMmio,svc.quiet,svc.uart,?_,svc.precise,
      edge.timing.2.2.1,?_⟩,h.modelReplay clear site rfl guard,
      issue.uniform.staging ha.cpu.world ha.dma ha.bar,h.cpu.core.priv⟩,
    post,res,fun pending => ev.symm.trans pending,t,issue,svc⟩
  · rw [← (raised_fields (sig i) b).2.2.2.2.1]
    exact svc.fixedFrame h.cpu.world (issue.frame.mono fun _ => Workspace.fixed h.cpu.world)
  · intro del
    exact Bool.noConfusion (post.cpu.free.symm.trans del.2)

end Kernel.Proofs.Direct.LoaderBoundary
