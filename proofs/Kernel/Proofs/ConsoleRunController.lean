import Kernel.Proofs.ConsoleRunOnline
import Kernel.Proofs.ConsoleRunEdge
import Kernel.Proofs.DmaRunHardware

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {b₀ b a c : PlatformState} {k i j : Nat} {o : StepObs} {online : Bool}
  {state : TraceStates} {obs : TraceEvents} {P : Check}

structure Controller (state : TraceStates) (obs : TraceEvents) (k : Nat) : Prop where
  live : DmaRun.Hardware (state k).nic.dev
  idle : DmaRun.BootIdle (state k).nic.dev
  observed : ObservedLinkUp state obs k
  pending : PendingHistory state obs k
  aenq : NicBar.AenqRegs (state k).nic.cfg (state k).cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem OnlineStatus.controller (h : OnlineStatus state obs k online) (on : online = true) :
    Controller state obs k := by
  obtain ⟨active,observed⟩ := h.published.2.mp on
  exact ⟨((DmaRun.online_iff _).mp active).2,h.idle on,observed,h.pending on,h.aenq on⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem from_controller
    (flag : ramReadU32 (state k).cpu.external KernelLinkMap.pinned.nicOnlineFlag =
      (if online then 1 else 0))
    (live : online = true → Controller state obs k) :
    OnlineStatus state obs k online := by
  refine ⟨⟨⟨flag,⟨?_,?_⟩⟩,fun on => (live on).pending⟩,fun on => (live on).idle,
    fun on => (live on).aenq⟩
  · intro on
    exact ⟨(DmaRun.online_iff _).mpr ⟨flag.trans (ite_eq_left on),(live on).live⟩,(live on).observed⟩
  · rintro ⟨active,_⟩
    have test := active.1.symm.trans flag
    cases online with
    | true => rfl
    | false => exact ((show (1 : UInt32) ≠ 0 by decide) test).elim

def BarFrame (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (a : PlatformState) : Prop :=
  Kernel.Proofs.Checked.Ena.barEvents a.nic.cfg a.cpu.external = [] ∧
    ∃ m, retiredMemory e (raiseSignal (sig k) a) = some m ∧
      Frame a.nic.cfg.bar0Range.contains a.cpu.external m

theorem quiet_bar (q : NicExec.Quiet w e sig k a c o) : BarFrame e sig k a := by
  obtain ⟨m,ret,fr⟩ := q.retired
  refine ⟨?_,m,ret,fr.mono (fun _ => Or.inr)⟩
  cases q with
  | issue _ step => exact step.ready.precise.ready.events
  | enter pre _ => exact pre.precise.ready.events
  | leave trip => exact trip.enter.precise.ready.events

theorem ReportStep.barFrame (h : ReportStep dest w e sig b₀ k a c o) :
    BarFrame e sig k a := by
  rcases h with quiet | pause | ⟨pre,⟨_,svc⟩,_⟩
  · exact quiet_bar quiet.1
  · exact quiet_bar pause.quiet
  obtain ⟨t,issue,_⟩ := svc.issued
  refine ⟨pre.precise.ready.events,_,issue.step.ram,?_⟩
  have fr := issue.frame
  rw [(raised_fields (sig k) a).2.2.2.2.1] at fr
  apply fr.mono
  intro p hp hu
  apply uart_not_nic pre.cpu.world p hu
  unfold Ena.Config.bar0Range at hp
  rw [pre.bar] at hp
  exact .inr hp

omit [Kernel.Proofs.NetworkConfig] in
theorem Controller.step (h : Controller state obs k) (atK : state k = a)
    (next : state (k+1) = c) (out : obs k = o) (edge : Edge e sig k a c o)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : BarFrame e sig k a) :
    Controller state obs (k+1) := by
  obtain ⟨t,step,rfl,rfl⟩ := retired_iff.mp edge
  obtain ⟨quiet,m,ret,fr⟩ := bar
  rw [← Option.some.inj (step.ram.symm.trans ret)] at fr
  have regs := h.aenq
  have paid := h.pending.budget
  rw [atK] at regs paid
  have result : DmaRun.Hardware (state (k+1)).nic.dev ∧
      DmaRun.BootIdle (state (k+1)).nic.dev ∧ LinkStep (state k) (state (k+1)) (obs k) := by
    have hardware := h.live
    have idle := h.idle
    rw [atK] at hardware idle
    rw [atK,next,out]
    generalize sig k = signal
    rcases signal with _ | (_ | _)
    all_goals
      obtain ⟨live,idle',event⟩ := DmaRun.hardware_step (a := a) (t := t) e dma hardware idle quiet fr paid regs
      exact ⟨live,idle',LinkStep.ofEvent event⟩
  obtain ⟨live,idle,tick⟩ := result
  obtain ⟨_,_,_,_,_,_,_,_,_,before,_⟩ := h.live
  have after := live
  obtain ⟨_,_,_,_,_,_,_,_,_,disabled,groups,_⟩ := after
  refine ⟨live,idle,observed_succ h.pending h.observed disabled groups tick,
    h.pending.succ before tick,?_⟩
  rw [next]
  generalize sig k = signal
  rcases signal with _ | (_ | _) <;> exact aenq_after e a t regs quiet fr

omit [Kernel.Proofs.NetworkConfig] in
theorem OnlineStatus.through
    (h : OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) i online)
    (start : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (path : Span e sig P i b j c)
    (bar : ∀ k a c o, Edge e sig k a c o → P k a c o → BarFrame e sig k a)
    (flag : ramReadU32 c.cpu.external KernelLinkMap.pinned.nicOnlineFlag =
      ramReadU32 b.cpu.external KernelLinkMap.pinned.nicOnlineFlag) :
    OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) j online := by
  have final := path.fold (fun k a => CoveredPrefix e sig b₀ k ∧ traceWith e sig b₀ k = a ∧
      a.nic.cfg.dma = c6iMetalLayout.nicDma ∧
      (online = true → Controller (traceWith e sig b₀) (obsWith e sig b₀) k))
    ⟨cov,start,dma,h.controller⟩ (by
      rintro k a y o ⟨covered,atK,pinned,live⟩ edge check
      obtain ⟨cov',atY,out⟩ := edge.actual atK covered
      exact ⟨cov',atY,by rw [edge.timing.2.2.1,pinned],
        fun on => (live on).step atK atY out edge pinned (bar k a y o edge check)⟩)
  refine from_controller ?_ final.2.2.2
  rw [final.2.1,flag,← start]
  exact h.published.1

end Kernel.Proofs.Direct.Console
