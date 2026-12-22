import Kernel.Proofs.SlotModel
import Kernel.Proofs.SlotModelBoundary
import Kernel.Proofs.RunNmiAccess
import Kernel.Proofs.Sampled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000

slot_rule CpuInput.alternate
slot_rule Site.replay

structure Ready (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) : Prop
    extends Boundary w e b where
  atTime : ∀ tick, Schedule.SlotCore (mkStepBindings e.staticBindings tick) (input e b)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b c : PlatformState} {o : StepObs} {t : BusCpu} {eff : Effect} {op : Form}

theorem Ready.ofLive (h : Live.Ready w e b) (mapping : Schedule.Rooted b.cpu.external b.cpu.CR3) :
    Ready w e b := by
  refine ⟨.ofLive h,?_⟩
  intro tick
  have a := h.cpu.atTime tick
  exact ⟨a.machine,a.cs ▸ kcs_flat,by rw [a.cs]; rfl,by rw [a.cs]; rfl,
    by rw [a.cs]; rfl,a.priv,a.debug,a.seg,mapping,a.stack⟩

theorem Ready.core (h : Ready w e b) : Schedule.SlotCore (bindAt e b) (input e b) :=
  h.atTime b.tsc

theorem Ready.access (h : Ready w e b) : RunNmi.Access (bindAt e b) (input e b) :=
  ⟨h.core.machine,h.core.cs,by rw [h.core.priv]; decide,h.core.debug,
    h.core.mapping.boot,h.core.mapping.path⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem event {s : BusCpu} {inst : Bindings} (h : Schedule.SlotCore inst s)
    (ev : Asynchronous_Event_Type) (v : Int) :
    Schedule.SlotCore inst {s with Current_Event := ev, Interrupt_Vector := v} := by
  have m := h.machine
  exact ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    h.cs,h.code,h.mode,h.rpl,h.priv,h.debug,h.seg,h.mapping,h.stack⟩

theorem Ready.raise (h : Ready w e b) (x : Option AsyncSignal) : Ready w e (raiseSignal x b) := by
  refine ⟨h.toBoundary.raise x,?_⟩
  intro tick
  rcases x with _ | (_ | v)
  · exact h.atTime tick
  · exact event (h.atTime tick) .NMI_Event b.cpu.Interrupt_Vector
  · exact event (h.atTime tick) .Interrupt_Event (Int.ofNat v.val)

theorem Ready.cpuInput (h : Ready w e b) (clear : ¬ Resume.Pending b) :
    letI : Bindings := bindAt e b
    CpuInput (input e b) := by
  letI : Bindings := bindAt e b
  have st := h.core
  have f := st.machine.env.features (input e b)
  exact ⟨⟨⟨st.cs,⟨st.machine.lme,st.machine.lma⟩,
           by rw [st.machine.cr4]; exact ⟨rfl,rfl⟩,⟨st.debug⟩,h.aet⟩,
         h.quiet clear,⟨f _,f _,f _,f _,f _,f _⟩,st⟩,h.code.codeImage,h.present⟩

theorem Ready.issue (h : Ready w e b) (clear : ¬ Resume.Pending b)
    (site : Site b.cpu.RIP op) (guard : op.guard (view b)) :
    ∃ t, Issued e b t (op.eval (view b) (sampleAt (input e b) op.bytes.length b.tsc)) := by
  letI : Bindings := bindAt e b
  have cpu := h.cpuInput clear
  obtain ⟨allowed,t,step,_,raw⟩ :=
    site.checked b.tsc rfl (input e b) cpu h.vmx site.bytes guard
  refine ⟨t,⟨step,?_⟩,allowed,raw⟩
  intro m status P sep same
  let other : Uart.Bus := ⟨m,status,[],[]⟩
  have apart : ∀ p, Support p → ¬ P p := fun p hp => sep p (.inl hp)
  obtain ⟨v,u,hv,hu,replay⟩ :=
    Site.replay (s := input e b) site b.tsc rfl h.vmx cpu guard other apart same rfl rfl
  have eq : v = t := StepResult.next.inj (Option.some.inj (hv.symm.trans step))
  subst v
  exact ⟨u,hu,replay⟩

theorem Issued.ready (issue : Issued e b t eff) (h : Ready w e b)
    (svc : Nmi.LiveServiced w e b t c o) : Ready w e c :=
  ⟨issue.boundary h.toBoundary svc,fun tick =>
    transfer (inst := mkStepBindings e.staticBindings tick) (t := input e c)
      (h.atTime tick) (issue.fixed svc) (issue.tables h.world svc)⟩

theorem ordinary (h : Ready w e b) (clear : ¬ Resume.Pending (raiseSignal (sig i) b))
    (site : Site b.cpu.RIP op) (guard : op.guard (view b)) :
    ∃ c o, Edge e sig i b c o ∧ Live.Tracked w e sig i b c o ∧ Ready w e c ∧
      Matches ((op.eval (view b) (reading e sig op i b)).apply (view b)) (view c) ∧
      Resume.Carries sig i b c ∧ ∃ t,
        Issued e (raiseSignal (sig i) b) t (op.eval (view b) (reading e sig op i b)) ∧
        Nmi.LiveServiced w e (raiseSignal (sig i) b) t c o := by
  have ha := h.raise (sig i)
  have viewEq := view_raise (sig i) b
  have pc : (raiseSignal (sig i) b).cpu.RIP = b.cpu.RIP := congrArg View.pc viewEq
  obtain ⟨t,issue⟩ := ha.issue (op := op) clear (pc.symm ▸ site) (viewEq.symm ▸ guard)
  rw [viewEq,(raised_fields (sig i) b).2.1] at issue
  obtain ⟨c,o,edge,tracked,_,res,carry,svc⟩ :=
    retire (sig := sig) (i := i) h.toBoundary issue ha.core.rpl ha.core.priv
  exact ⟨c,o,edge,tracked,issue.ready ha svc,res,carry,t,issue,svc⟩

end Kernel.Proofs.Direct.SlotModel
