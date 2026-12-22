import Kernel.Proofs.KeyIstScrubStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i j : Nat} {b c : PlatformState} {o : StepObs} {t : BusCpu}

namespace ScrubIssue

variable (h : ScrubIssue e b j t)
include h

theorem service (r : Live.Ready w e b) :
    Nmi.LiveServiced w e b t (complete e b t).1 (complete e b t).2 := by
  have priv : t.CPL = 0 := Eq.trans (congrArg (·.CPL) h.raw.fixed) r.cpu.core.priv
  refine Nmi.liveService r.cpu.world r.precise r.dma r.bar h.uniform r.cpu.core.cs priv
    (h.frame.mono fun _ hp hit => InterruptFrame.off_nic r.cpu.world hit hp) ?_ h.raw.port
  rw [h.bus,(BusMemory.exact_log _ _ _ (scrubInside h.slot).1).2]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem fixed (svc : Nmi.LiveServiced w e b t c o) : fixedPart c.cpu = fixedPart b.cpu := by
  rw [svc.cpu]
  exact h.raw.fixed

theorem context (r : Live.Ready w e b) (svc : Nmi.LiveServiced w e b t c o) :
    Nmi.ContextAt e c := by
  apply svc.context r.cpu.world
  apply Nmi.Context.transfer (s := input e b) r.context h.raw.fixed
  · exact h.frame.mono fun _ hp => hp.off_nmi
  · rw [h.bus]
    exact InterruptFrame.Backed.store (u := (input e b).external)
      (Nmi.Context.backed r.context) _ _

theorem ready (r : Live.Ready w e b) (svc : Nmi.LiveServiced w e b t c o) :
    Live.Ready w e c := by
  have hw := r.cpu.world
  have eq := h.fixed svc
  have ev : c.cpu.Current_Event = b.cpu.Current_Event := congrArg (·.Current_Event) eq
  have fi : interruptFlag c.cpu = interruptFlag b.cpu :=
    extractLsb'_rflags_of_fixedPart eq 9 (by decide) (by decide) (by decide)
  have code := r.cpu.code.frame
    (h.frame.mono fun p hp => InterruptReplay.fixed_outside hw p (.inl hp))
  refine ⟨⟨hw,svc.immutable hw code,svc.present hw ?_,?_,?_,
    Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) eq) r.cpu.aet,
    fi.trans r.cpu.masked,Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) eq) r.cpu.free,
    Eq.trans (congrArg (·.VMX_Operation_Mode) eq) r.cpu.vmx,?_⟩,
    h.context r svc,svc.precise,svc.dma r.dma,svc.bar r.bar⟩
  · intro p hp
    rw [h.frame p (Inputs.stable hw hp).1]
    exact r.cpu.present p hp
  · apply svc.atTime hw
    intro tick
    apply EntryCore.transferUsed (inst := mkStepBindings e.staticBindings tick) (t := t)
      (r.cpu.atTime tick) h.raw.fixed
    exact h.frame.mono fun _ hp => (Inputs.stable hw (Direct.Inputs.tables hp.area)).1
  · exact executionReady_of_fixedPart r.cpu.run
      (congrArg (fun s => {s with Current_Event := Asynchronous_Event_Type.No_Event}) eq)
  · rw [ev]
    exact r.cpu.event

omit [Kernel.Proofs.NetworkConfig] in
theorem word (hw : valid w) (svc : Nmi.LiveServiced w e b t c o) :
    WordAt c.cpu.external (scrubAddr j) 0 := by
  have zero : WordAt t.external.ram (scrubAddr j) 0 := by
    rw [h.bus]
    exact BusMemory.store_word _ _ _
  exact zero.frame (svc.region hw) fun k hk => .inr (.inr ((scrubInside h.slot).byte k hk))

end ScrubIssue

structure ScrubStore (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (j i : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  before : Live.Ready w e b
  pc : b.cpu.RIP = scrubPc j
  clear : ¬ Resume.Pending (raiseSignal (sig i) b)
  actual : ∃ t, ScrubIssue e (raiseSignal (sig i) b) j t ∧
    Nmi.LiveServiced w e (raiseSignal (sig i) b) t c o
  tracked : Live.Tracked w e sig i b c o
  ready : Live.Ready w e c
  next : c.cpu.RIP = scrubPc (j+1)
  regs : c.cpu.GPR = b.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  word : WordAt c.cpu.external (scrubAddr j) 0
  frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external

theorem scrubStore (h : Live.Ready w e b) (hj : j < 5) (pc : b.cpu.RIP = scrubPc j)
    (clear : ¬ Resume.Pending (raiseSignal (sig i) b)) :
    ∃ c o, Edge e sig i b c o ∧ ScrubStore w e sig j i b c o ∧ Resume.Carries sig i b c := by
  let a := raiseSignal (sig i) b
  have ha : Live.Ready w e a := h.raise (sig i)
  have same : view a = view b := view_raise (sig i) b
  have ip : a.cpu.RIP = scrubPc j := (congrArg View.pc same).trans pc
  obtain ⟨t,issue⟩ := scrubIssue ha clear hj ip
  have svc := issue.service ha
  have post := issue.ready ha svc
  have edge : Edge e sig i b (complete e a t).1 (complete e a t).2 := svc.exactStep
  have ev : (complete e a t).1.cpu.Current_Event = a.cpu.Current_Event :=
    congrArg (·.Current_Event) (issue.fixed svc)
  have ram : a.cpu.external = b.cpu.external := (raised_fields (sig i) b).2.2.2.2.1
  refine ⟨_,_,edge,⟨h,pc,clear,⟨t,issue,svc⟩,?_,post,?_,?_,?_,issue.word h.cpu.world svc,?_⟩,
    fun pending => ev.symm.trans pending⟩
  · refine ⟨svc.safe,svc.privateStep,svc.noMmio,svc.quiet,svc.uart,?_,svc.precise,
      edge.timing.2.2.1,fun del => Bool.noConfusion (post.cpu.free.symm.trans del.2)⟩
    rw [← ram]
    exact svc.fixedFrame h.cpu.world (issue.frame.mono (InterruptReplay.fixed_outside h.cpu.world))
  · exact (congrArg (·.RIP) svc.cpu).trans issue.raw.pc
  · exact (congrArg (·.GPR) svc.cpu).trans (issue.raw.regs.trans (congrArg View.regs same))
  · exact (congrArg (·.RFLAGS) svc.cpu).trans (issue.raw.flags.trans (congrArg View.flags same))
  · rw [← ram]
    exact (issue.frame.mono fun _ hp => hp.1).trans (svc.frame.mono fun _ hp => hp.2)

theorem ScrubStore.journal (s : ScrubStore w e sig j i b c o) :
    storesAt e (raiseSignal (sig i) b) = BusMemory.entries (scrubAddr j) 0#64 := by
  obtain ⟨_,issue,_⟩ := s.actual
  exact issue.journal

theorem ScrubStore.stored (s : ScrubStore w e sig j i b c o)
    {p : Addr} {v : UInt8} (hit : (p,v) ∈ storesAt e (raiseSignal (sig i) b)) :
    KernelLinkMap.pinned.isPrivateIst2ScrubPc b.cpu.RIP ∧
    NmiFrameBytes awsInterruptProfile p ∧ v = 0 := by
  obtain ⟨_,issue,_⟩ := s.actual
  exact ⟨s.pc.symm ▸ scrubSite issue.slot,(issue.stored hit).2⟩

end Kernel.Proofs.Direct.KeyHandoff
