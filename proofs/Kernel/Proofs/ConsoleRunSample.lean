import Kernel.Proofs.ConsoleRunScheduled
import Kernel.Proofs.ConsoleSafety

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {i j k : Nat} {b₀ b a c : PlatformState} {o : StepObs} {op : Op} {mask : UInt8}

structure Position (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (i : Nat) (b : PlatformState) : Prop where
  ready : Live.Ready w e b
  map : Mapped (input e b)
  covered : CoveredPrefix e sig b₀ i
  atIndex : traceWith e sig b₀ i = b
  index : b.stepNum = i
  clock : b.tsc = e.clock.sample i
  prior : PreUser (traceWith e sig b₀) i

def Access (dest : Destination) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b₀ : PlatformState) : Check :=
  fun k a c o => Pause w e sig k a c o ∨
    (Live.Ready w e a ∧ (∃ op, Serviced op w e (raiseSignal (sig k) a) c o) ∧
      Checked dest w e (traceWith e sig b₀) (obsWith e sig b₀) k)

theorem Access.checked (h : Access dest w e sig b₀ k a c o)
    (seen : o = obsWith e sig b₀ k) :
    Checked dest w e (traceWith e sig b₀) (obsWith e sig b₀) k := by
  rcases h with pause | step
  · exact Checked.silent (seen ▸ pause.tracked.uart)
  · exact step.2.2

theorem Access.ring (h : Access dest w e sig b₀ k a c o) : a.cpu.CPL = 0 := by
  rcases h with pause | step
  · exact pause.ring
  · exact step.1.cpu.core.priv

theorem Access.staging (h : Access dest w e sig b₀ k a c o) :
    StagingStep e (raiseSignal (sig k) a) c o := by
  rcases h with pause | ⟨_,⟨_,svc⟩,_⟩
  · exact pause.staging
  · exact svc.staging

theorem Delayed.trace (h : Delayed w e sig i b k a) (start : Position w e sig b₀ i b)
    (svc : Serviced op w e (raiseSignal (sig k) a) c o) :
    Live.AtTrace e sig b₀ k a c o ∧ i ≤ k ∧ Silent (obsWith e sig b₀) i k ∧
    PreUser (traceWith e sig b₀) k ∧ Position w e sig b₀ (k+1) c := by
  have edge : Edge e sig k a c o := svc.step
  have tr := Live.AtTrace.ofSpan h.path edge start.atIndex start.covered start.index start.clock
  obtain ⟨lo,silent⟩ := Silent.ofSpan h.path start.atIndex start.covered
    (fun _ pause => pause.tracked.uart)
  have prior := start.prior.through (n := k) (by
    intro j hj lt
    rw [((h.path.traced start.atIndex start.covered).2.2 j hj lt).ring]
    decide)
  have ring : a.cpu.CPL = 0 := h.ready.cpu.core.priv
  exact ⟨tr,lo,silent,prior,svc.ready,svc.mapped,tr.coveredNext,tr.stateNext.symm,
    tr.indexNext,tr.clockNext,prior.succ (tr.state ▸ ring)⟩

theorem Delayed.poll (h : Delayed w e sig i b k a)
    (svc : Serviced .poll w e (raiseSignal (sig k) a) c o)
    (site : Op.poll.At (input e b))
    (req : (regRdi b.cpu).toNat % 256 = mask.toNat) :
    let status := e.uartStatus a.stepNum
    c.cpu.RIP = KernelLinkMap.pinned.uartStatusPollNextPc ∧
    c.cpu.GPR = (view b).put 10 (status.toBitVec.setWidth 64) ∧
    c.cpu.RFLAGS = b.cpu.RFLAGS ∧
    Frame (Resume.StableByte w) b.cpu.external c.cpu.external ∧
    (status ≠ 0xff → status &&& mask ≠ 0 → Poll e a c mask) := by
  have facts := raised_fields (sig k) a
  have hv := view_raise (sig k) a
  have pc : a.cpu.RIP = KernelLinkMap.pinned.uartStatusPollPc :=
    h.matchView.pc.trans site.1
  have ip : c.cpu.RIP = KernelLinkMap.pinned.uartStatusPollNextPc := by
    have next : c.cpu.RIP = (raiseSignal (sig k) a).cpu.RIP + 4 := svc.pc
    rw [next,facts.2.2.2.2.2.1,pc]
    rfl
  have regs : (raiseSignal (sig k) a).cpu.GPR = b.cpu.GPR :=
    (congrArg View.regs hv).trans h.matchView.regs
  have ram : Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
      (raiseSignal (sig k) a).cpu.external c.cpu.external := svc.memory
  rw [facts.2.2.2.2.1] at ram
  have ring : a.cpu.CPL = 0 := h.ready.cpu.core.priv
  refine ⟨ip,?_,svc.flags.trans ((congrArg View.flags hv).trans h.matchView.flags),
    h.stable.trans (ram.mono fun _ hp => hp.2),?_⟩
  · change c.cpu.GPR = Vector.set b.cpu.GPR (gprIndex 10)
      ((e.uartStatus a.stepNum).toBitVec.setWidth 64)
    rw [← regs,← facts.2.2.1]
    exact svc.regs
  · intro present bit
    have g : a.cpu.GPR = b.cpu.GPR := h.matchView.regs
    refine ⟨?_,?_,?_,present,bit⟩
    · simp [uartStatusPoll,ring,pc,ip]
    · unfold regRdx
      rw [g]
      exact site.2
    · unfold regRdi
      rw [g]
      exact req

theorem poll (he : EnvValid c6iMetalLayout e) (start : Position w e sig b₀ i b)
    (site : Op.poll.At (input e b)) (req : (regRdi b.cpu).toNat % 256 = mask.toNat) :
    Resume.PlanCost e sig (Access dest w e sig b₀) 1 i b (fun j c =>
      Position w e sig b₀ j c ∧ Silent (obsWith e sig b₀) i j ∧
      Frame (Resume.StableByte w) b.cpu.external c.cpu.external ∧
      ∃ k, i ≤ k ∧ j = k+1 ∧ c.cpu.RIP = KernelLinkMap.pinned.uartStatusPollNextPc ∧
        c.cpu.GPR = (view b).put 10 ((e.uartStatus k).toBitVec.setWidth 64) ∧
        c.cpu.RFLAGS = b.cpu.RFLAGS ∧
        (e.uartStatus k ≠ 0xff → e.uartStatus k &&& mask ≠ 0 →
          uartReadyFor e (traceWith e sig b₀) (obsWith e sig b₀) j mask)) := by
  refine scheduled he start.ready start.map site (fun h => .inl h) ?_
  intro k a c o h svc
  obtain ⟨tr,lo,silent,_,post⟩ := h.trace start svc
  obtain ⟨ip,regs,flags,frame,ok⟩ := h.poll svc site req
  have quiet : o.uartWrites = [] := svc.writes
  have actual : (obsWith e sig b₀ k).uartWrites = [] := tr.observed ▸ quiet
  rw [tr.index] at regs ok
  exact ⟨.inr ⟨h.ready,⟨_,svc⟩,.silent actual⟩,post,silent.trans (.single actual),frame,
    k,lo,rfl,ip,regs,flags,fun present bit => (ok present bit).atTrace tr quiet⟩

end Kernel.Proofs.Direct.Console
