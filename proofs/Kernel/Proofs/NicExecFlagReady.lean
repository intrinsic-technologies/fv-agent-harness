import Kernel.Proofs.NicExecFlagReplay
import Kernel.Proofs.NicExecFlagJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {t : BusCpu} {o : StepObs} {v : BitVec 32}
  {p pc : Addr} {i : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem offFlagCode (hp : imm p) : ¬ Window 0x62a9d8 4 p := by
  unfold imm inText inRO at hp
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem offFlagFixed (hw : valid w) (hp : Fixed w p) : ¬ Window 0x62a9d8 4 p := by
  rcases hp with code | payload | outside
  · exact offFlagCode code
  · have := (payload_iff hw _ _).mp payload
    unfold Window
    omega
  · intro flag
    apply outside
    left
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    unfold Window at flag
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem FlagIssue.fixed (h : FlagIssue e b t v) (svc : Nmi.LiveServiced w e b t c o) :
    fixedPart c.cpu = fixedPart b.cpu := by
  rw [svc.cpu]
  exact h.raw.fixed

theorem FlagIssue.context (h : FlagIssue e b t v) (pre : Live.Ready w e b)
    (svc : Nmi.LiveServiced w e b t c o) : Nmi.ContextAt e c := by
  apply svc.context pre.cpu.world
  apply Nmi.Context.transfer (s := input e b) pre.context h.raw.fixed
  · apply h.frame.mono
    intro p hp
    unfold Descriptors.Area at hp
    unfold Window
    omega
  · apply (Nmi.Context.backed pre.context).frame
    apply h.frame.mono
    intro p hp
    rw [InterruptFrame.inside] at hp
    unfold Window
    omega

theorem FlagIssue.ready (h : FlagIssue e b t v) (pre : Live.Ready w e b)
    (svc : Nmi.LiveServiced w e b t c o) : Live.Ready w e c := by
  have hw := pre.cpu.world
  have eq := h.fixed svc
  have ev : c.cpu.Current_Event = b.cpu.Current_Event := congrArg (·.Current_Event) eq
  have fi : interruptFlag c.cpu = interruptFlag b.cpu :=
    extractLsb'_rflags_of_fixedPart eq 9 (by decide) (by decide) (by decide)
  refine ⟨⟨hw,svc.immutable hw (pre.cpu.code.frame (h.frame.mono fun _ => offFlagCode)),
    svc.present hw ?_,?_,?_,Eq.trans (congrArg (fun x => x.AET_EVENT_CTRL.ENABLE) eq) pre.cpu.aet,
    fi.trans pre.cpu.masked,Eq.trans (congrArg (fun x => x.Event_Blocked.NMI_BLOCKED) eq) pre.cpu.free,
    Eq.trans (congrArg (·.VMX_Operation_Mode) eq) pre.cpu.vmx,?_⟩,
    h.context pre svc,svc.precise,svc.dma pre.dma,svc.bar pre.bar⟩
  · rw [h.ram]
    exact (Write.store 0x62a9d8 v).present pre.cpu.present
  · apply svc.atTime hw
    intro tick
    apply EntryCore.transferUsed (inst := mkStepBindings e.staticBindings tick) (t := t)
      (pre.cpu.atTime tick) h.raw.fixed
    apply h.frame.mono
    intro p hp
    have area := hp.area
    unfold BootPT.area at area
    unfold Window
    omega
  · exact executionReady_of_fixedPart pre.cpu.run
      (congrArg (fun s => {s with Current_Event := Asynchronous_Event_Type.No_Event}) eq)
  · rw [ev]
    exact pre.cpu.event

structure FlagWitness (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (pc : Addr) (v : BitVec 32) (i : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  before : Live.Ready w e b
  site : FlagSite pc v
  ip : b.cpu.RIP = pc
  clear : ¬ Resume.Pending (raiseSignal (sig i) b)
  service : ∃ t, FlagIssue e (raiseSignal (sig i) b) t v ∧
    Nmi.LiveServiced w e (raiseSignal (sig i) b) t c o

namespace FlagWitness
variable (h : FlagWitness w e sig pc v i b c o)
include h

theorem edge : Edge e sig i b c o := by
  obtain ⟨_,_,svc⟩ := h.service
  exact svc.exactStep

theorem ready : Live.Ready w e c := by
  obtain ⟨_,issue,svc⟩ := h.service
  exact issue.ready (h.before.raise _) svc

theorem ring : b.cpu.CPL = 0 := h.before.cpu.core.priv

theorem tracked : Live.Tracked w e sig i b c o := by
  obtain ⟨_,issue,svc⟩ := h.service
  refine ⟨svc.safe,svc.privateStep,svc.noMmio,svc.quiet,svc.uart,?_,svc.precise,
    h.edge.timing.2.2.1,?_⟩
  · rw [← (raised_fields (sig i) b).2.2.2.2.1]
    exact svc.fixedFrame h.before.cpu.world
      (issue.frame.mono fun _ => offFlagFixed h.before.cpu.world)
  · intro del
    exact Bool.noConfusion (h.ready.cpu.free.symm.trans del.2)

theorem root : c.cpu.CR3 = b.cpu.CR3 := by
  obtain ⟨_,issue,svc⟩ := h.service
  exact Eq.trans (congrArg (·.CR3) (issue.fixed svc)) (raised_fields (sig i) b).2.2.2.2.2.2.2.1

theorem uniform : ∃ t, InterruptReplay.Uniform e (raiseSignal (sig i) b) t := by
  obtain ⟨t,issue,_⟩ := h.service
  exact ⟨t,issue.uniform⟩

theorem journal : storesAt e (raiseSignal (sig i) b) = (Write.store 0x62a9d8 v).journal := by
  obtain ⟨_,issue,_⟩ := h.service
  exact issue.journal

theorem replay : MacLog.Replays e (raiseSignal (sig i) b) := by
  obtain ⟨_,issue,_⟩ := h.service
  exact .realizes issue.uniform.1 issue.raw

theorem mac : MacLog.Untouched (storesAt e (raiseSignal (sig i) b)) := by
  rw [h.journal]
  exact flagNoMac _

theorem retired : retiredMemory e (raiseSignal (sig i) b) =
    some (memStore b.cpu.external 0x62a9d8 v) :=
  flagRetirement h.replay h.journal

theorem flag : (ramReadU32 c.cpu.external MacLog.flag).toBitVec = v :=
  flagAfterService h.before.cpu.world h.edge h.before.dma h.before.bar h.retired

theorem stable : Frame (Resume.StableByte w) (memStore b.cpu.external 0x62a9d8 v)
    c.cpu.external := by
  obtain ⟨_,issue,svc⟩ := h.service
  have after := svc.frame
  rw [issue.ram,(raised_fields (sig i) b).2.2.2.2.1] at after
  exact after.mono fun _ hp => hp.2

theorem result : Matches ((flagEffect v (view b)).apply (view b)) (view c) := by
  obtain ⟨_,issue,svc⟩ := h.service
  have mt := issue.result h.before.cpu.world svc
  rw [view_raise] at mt
  exact mt

end FlagWitness
end Kernel.Proofs.Direct.NicExec
