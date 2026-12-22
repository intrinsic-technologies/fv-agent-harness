import Kernel.Proofs.NicAdminLoadReplay
import Kernel.Proofs.NicExecLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open FlowCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {o : StepObs} {i : Nat} {pc : Addr}
  {t : BusCpu} {op : Form} {eff : Effect}

omit [Kernel.Proofs.NetworkConfig] in
theorem LoadIssue.ram (h : LoadIssue e b t eff) : t.external.ram = b.cpu.external :=
  congrArg Uart.Bus.ram h.bus

omit [Kernel.Proofs.NetworkConfig] in
theorem LoadIssue.fixed (h : LoadIssue e b t eff) (service : Nmi.LiveServiced w e b t c o) :
    fixedPart c.cpu = fixedPart b.cpu := by
  rw [service.cpu]
  exact h.raw.fixed

theorem LoadIssue.ready (h : LoadIssue e b t eff) (pre : Live.Ready w e b)
    (service : Nmi.LiveServiced w e b t c o) : Live.Ready w e c := by
  have hw := pre.cpu.world
  have eq := h.fixed service
  have ev : c.cpu.Current_Event = b.cpu.Current_Event := congrArg (·.Current_Event) eq
  have fi : interruptFlag c.cpu = interruptFlag b.cpu :=
    extractLsb'_rflags_of_fixedPart eq 9 (by decide) (by decide) (by decide)
  refine ⟨⟨hw,service.immutable hw ?_,service.present hw ?_,?_,?_,
    Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) eq) pre.cpu.aet,
    fi.trans pre.cpu.masked,Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) eq) pre.cpu.free,
    Eq.trans (congrArg (·.VMX_Operation_Mode) eq) pre.cpu.vmx,?_⟩,
    service.context hw ?_,service.precise,service.dma pre.dma,service.bar pre.bar⟩
  · rw [h.ram]
    exact pre.cpu.code
  · rw [h.ram]
    exact pre.cpu.present
  · apply service.atTime hw
    intro tick
    apply EntryCore.transferUsed (inst := mkStepBindings e.staticBindings tick) (t := t)
      (pre.cpu.atTime tick) h.raw.fixed
    rw [h.ram]
    exact Frame.refl _
  · exact executionReady_of_fixedPart pre.cpu.run
      (congrArg (fun s => {s with Current_Event := Asynchronous_Event_Type.No_Event}) eq)
  · rw [ev]
    exact pre.cpu.event
  · apply Nmi.Context.transfer (s := input e b) pre.context h.raw.fixed
    · rw [h.ram]
      exact Frame.refl _
    · rw [h.ram]
      exact Nmi.Context.backed pre.context

omit [Kernel.Proofs.NetworkConfig] in
theorem LoadIssue.result (h : LoadIssue e b t eff) (hw : valid w)
    (service : Nmi.LiveServiced w e b t c o) : Matches (eff.apply (view b)) (view c) := by
  refine ⟨Eq.trans (congrArg (·.RIP) service.cpu) h.raw.pc,
    Eq.trans (congrArg (·.GPR) service.cpu) h.raw.regs,
    Eq.trans (congrArg (·.RFLAGS) service.cpu) h.raw.flags,?_⟩
  change Frame Inputs (eff.write.ram b.cpu.external) c.cpu.external
  rw [h.none]
  change Frame Inputs b.cpu.external c.cpu.external
  rw [← h.ram]
  exact service.frame.mono fun _ hp => (Inputs.stable hw hp).2

structure LoadWitness (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (pc : Addr) (op : Form) (i : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  site : LoadSite pc op
  ip : b.cpu.RIP = pc
  before : Live.Ready w e b
  backed : DmaBacked b.cpu.external
  guard : op.guard (view b)
  clear : ¬ Resume.Pending (raiseSignal (sig i) b)
  edge : Edge e sig i b c o
  tracked : Live.Tracked w e sig i b c o
  result : Matches ((op.eval (view b) (reading e sig op i b)).apply (view b)) (view c)
  issued : ∃ t, LoadIssue e (raiseSignal (sig i) b) t (op.eval (view b) (reading e sig op i b)) ∧
    Nmi.LiveServiced w e (raiseSignal (sig i) b) t c o

namespace LoadWitness

variable (h : LoadWitness w e sig pc op i b c o)
include h

theorem stores : storesAt e (raiseSignal (sig i) b) = [] := by
  obtain ⟨_,issue,_⟩ := h.issued
  exact issue.stores

theorem retired : retiredMemory e (raiseSignal (sig i) b) = some b.cpu.external := by
  obtain ⟨_,issue,_⟩ := h.issued
  rw [issue.memory,(raised_fields (sig i) b).2.2.2.2.1]

theorem after : Live.Ready w e c := by
  obtain ⟨_,issue,svc⟩ := h.issued
  exact issue.ready (h.before.raise _) svc

theorem frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external := by
  obtain ⟨_,issue,svc⟩ := h.issued
  have fr := svc.frame
  rw [issue.ram,(raised_fields (sig i) b).2.2.2.2.1] at fr
  exact fr.mono fun _ hp => hp.2

theorem backedAfter : DmaBacked c.cpu.external := by
  obtain ⟨_,_,eq,_,_,_,journal,_⟩ := cpu_retirement h.edge
  have mem := Option.some.inj (eq.symm.trans h.retired)
  intro p hp
  rw [← journal,mem,Service.replay_byte]
  cases Service.lastStore o.deviceJournal p with
  | some => rfl
  | none => exact h.backed p hp

theorem carries : Resume.Carries sig i b c := by
  obtain ⟨_,issue,svc⟩ := h.issued
  have ev : c.cpu.Current_Event = (raiseSignal (sig i) b).cpu.Current_Event :=
    congrArg (·.Current_Event) (issue.fixed svc)
  exact fun pending => ev.symm.trans pending

end LoadWitness

end Kernel.Proofs.Direct.NicAdmin
