import Kernel.Proofs.LiveCertificateReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Live
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i : Nat} {b c : PlatformState} {o : StepObs}
variable {t : BusCpu} {op : Form} {eff : Effect}

structure Issued (e : PlatformEnv) (b : PlatformState) (t : BusCpu) (eff : Effect) : Prop where
  uniform : InterruptReplay.Uniform e b t
  allowed : eff.write.allowed
  raw : Realizes (input e b) t eff

theorem Ready.issue (h : Ready w e b) (clear : ¬ Resume.Pending b)
    (site : Site b.cpu.RIP op) (guard : op.guard (view b)) :
    ∃ t, Issued e b t (op.eval (view b) (sampleAt (input e b) op.bytes.length b.tsc)) := by
  letI : Bindings := bindAt e b
  have cpu := h.cpu.cpuInput clear
  obtain ⟨allowed,t,step,_,raw⟩ :=
    site.checked b.tsc rfl (input e b) cpu h.cpu.vmx site.bytes guard
  refine ⟨t,⟨step,?_⟩,allowed,raw⟩
  intro m status P sep same
  let other : Uart.Bus := ⟨m,status,[],[]⟩
  have apart : ∀ p, Support p → ¬ P p := fun p hp => sep p (.inl hp)
  obtain ⟨v,u,hv,hu,replay⟩ :=
    Site.replay (s := input e b) site b.tsc rfl h.cpu.vmx cpu guard other apart same rfl rfl
  have eq : v = t := StepResult.next.inj (Option.some.inj (hv.symm.trans step))
  subst v
  exact ⟨u,hu,replay⟩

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
  exact Write.keep issue.allowed _

theorem service (h : Ready w e b) :
    Nmi.LiveServiced w e b t (complete e b t).1 (complete e b t).2 := by
  have priv : t.CPL = 0 := Eq.trans (congrArg (·.CPL) issue.raw.fixed) h.cpu.core.priv
  refine Nmi.liveService h.cpu.world h.precise h.dma h.bar issue.uniform h.cpu.core.cs priv
    (issue.frame.mono fun _ => Workspace.device h.cpu.world) ?_ issue.raw.port
  rw [issue.raw.bus,(Write.log issue.allowed _).2]
  rfl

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
    Nmi.ContextAt e c := by
  apply svc.context h.cpu.world
  apply Nmi.Context.transfer (s := input e b) h.context issue.raw.fixed
  · apply issue.frame.mono
    intro p hp
    unfold Descriptors.Area at hp
    unfold Workspace
    omega
  · apply (Nmi.Context.backed h.context).frame
    apply issue.frame.mono
    intro p hp
    rw [InterruptFrame.inside] at hp
    unfold Workspace
    omega

theorem ready (h : Ready w e b) (svc : Nmi.LiveServiced w e b t c o) :
    Ready w e c := by
  have hw := h.cpu.world
  have eq := issue.fixed svc
  have ev : c.cpu.Current_Event = b.cpu.Current_Event := congrArg (·.Current_Event) eq
  have fi : interruptFlag c.cpu = interruptFlag b.cpu :=
    extractLsb'_rflags_of_fixedPart eq 9 (by decide) (by decide) (by decide)
  refine ⟨⟨hw,svc.immutable hw (h.cpu.code.frame (issue.frame.mono fun _ => Workspace.code)),
    svc.present hw ?_,?_,?_,Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) eq) h.cpu.aet,
    fi.trans h.cpu.masked,Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) eq) h.cpu.free,
    Eq.trans (congrArg (·.VMX_Operation_Mode) eq) h.cpu.vmx,?_⟩,
    issue.context h svc,svc.precise,svc.dma h.dma,svc.bar h.bar⟩
  · rw [issue.ram]
    exact eff.write.present h.cpu.present
  · apply svc.atTime hw
    intro tick
    exact EntryCore.transferUsed (inst := mkStepBindings e.staticBindings tick) (t := t)
      (h.cpu.atTime tick) issue.raw.fixed (issue.frame.mono fun _ => Workspace.tables)
  · exact executionReady_of_fixedPart h.cpu.run
      (congrArg (fun s => {s with Current_Event := Asynchronous_Event_Type.No_Event}) eq)
  · rw [ev]
    exact h.cpu.event

end Issued

theorem ordinary (h : Ready w e b) (clear : ¬ Resume.Pending (raiseSignal (sig i) b))
    (site : Site b.cpu.RIP op) (guard : op.guard (view b)) :
    ∃ c o sample, Edge e sig i b c o ∧ Tracked w e sig i b c o ∧ Ready w e c ∧
      Matches ((op.eval (view b) sample).apply (view b)) (view c) ∧ Resume.Carries sig i b c := by
  let a := raiseSignal (sig i) b
  have ha : Ready w e a := h.raise (sig i)
  have viewEq : view a = view b := view_raise (sig i) b
  have pc : a.cpu.RIP = b.cpu.RIP := congrArg View.pc viewEq
  obtain ⟨t,issue⟩ := ha.issue (op := op) clear (pc.symm ▸ site) (viewEq.symm ▸ guard)
  have svc := issue.service ha
  have post := issue.ready ha svc
  have res := issue.result h.cpu.world svc
  rw [viewEq] at res
  have edge : Edge e sig i b (complete e a t).1 (complete e a t).2 := svc.exactStep
  have ev : (complete e a t).1.cpu.Current_Event = a.cpu.Current_Event :=
    congrArg (·.Current_Event) (issue.fixed svc)
  refine ⟨_,_,sampleAt (input e a) op.bytes.length a.tsc,edge,
    ⟨svc.safe,svc.privateStep,svc.noMmio,svc.quiet,svc.uart,?_,svc.precise,
      edge.timing.2.2.1,?_⟩,post,res,fun pending => ev.symm.trans pending⟩
  · rw [← (raised_fields (sig i) b).2.2.2.2.1]
    exact svc.fixedFrame h.cpu.world (issue.frame.mono fun _ => Workspace.fixed h.cpu.world)
  · intro del
    exact Bool.noConfusion (post.cpu.free.symm.trans del.2)

end Kernel.Proofs.Direct.Live
