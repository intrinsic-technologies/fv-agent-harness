import Kernel.Proofs.NicBarDisableStep
import Kernel.Proofs.NicBarEventLink
import Kernel.Proofs.NicBarPending
import Kernel.Proofs.RunServiceTargets
import Kernel.Proofs.DmaRunServiceWrites

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open FlowCert (disableBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Watch (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (start h : Nat) (up : Bool) (k : Nat) (x : PlatformState) : Prop where
  rx : RunService.Active e sig b 0 [] k x
  covered : CoveredPrefix e sig b k
  history : EventHistory (traceWith e sig b) (obsWith e sig b) start k
  ring : EventRing x.nic.dev x.cpu.external h up
  credits : x.nic.dev.ctrl.credits = h+16
  regs : AdminRegs x.nic.cfg x.cpu.external
  bytes : NicAdmin.AqBytes x.cpu.external 10 (NicAdmin.wire 10 disableBytes)
  status : (Request x.nic.dev ∧ x.nic.dev.ctrl.adminTail = some 11) ∨
    (Answered x.nic.dev ∧ (x.nic.dev.ctrl.failed = false →
      ∃ d, DisabledAt (traceWith e sig b) (obsWith e sig b) d k))

variable {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {start k j h : Nat} {up : Bool} {o : StepObs}

theorem Effect.watch (eff : Effect h up x y o) (req : Request x.nic.dev)
    (edge : Edge e sig k x y o) (actual : traceWith e sig b k = x)
    (cov : CoveredPrefix e sig b k)
    (history : EventHistory (traceWith e sig b) (obsWith e sig b) start k)
    (credit : x.nic.dev.ctrl.credits = h+16) (rx : RunService.Active e sig b 0 [] (k+1) y)
    (regs : AdminRegs y.nic.cfg y.cpu.external)
    (bytes : NicAdmin.AqBytes y.cpu.external 10 (NicAdmin.wire 10 disableBytes)) :
    Watch e sig b start h up (k+1) y := by
  obtain ⟨covered,after,_⟩ := edge.actual actual cov
  refine ⟨rx,covered,history.extend ((Span.zero k x).snoc edge eff.trace) actual cov,
    eff.ring,eff.credits.trans credit,regs,bytes,?_⟩
  rcases eff.action with pending|done
  · exact .inl pending
  refine .inr ⟨done,fun clean => ⟨k,DisabledAt.start k ?_ ?_⟩⟩
  · rw [actual]; exact req.was
  · rw [after]
    have state : EventState h up y := ⟨rx.scheduled.dma,done.idle,eff.ring,
      rx.aenq,rx.rxReady.toProgrammed⟩
    exact state.draining (done.ok clean).1 (done.ok clean).2

theorem wireAfter {m : Ram} (rx : RunService.Active e sig b 0 [] k x)
    (edge : Edge e sig k x y o) (safe : RunService.Preserves e sig k x y o)
    (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (bytes : NicAdmin.AqBytes m 10 (NicAdmin.wire 10 disableBytes)) :
    NicAdmin.AqBytes y.cpu.external 10 (NicAdmin.wire 10 disableBytes) := by
  obtain ⟨t,bus,eq,_⟩ := retired_iff.mp edge
  have pinned : (raiseSignal (sig k) x).nic.cfg.dma = c6iMetalLayout.nicDma := by
    rw [(raised_fields _ _).1,rx.scheduled.dma]
  have keep := (DmaRun.service_inputs pinned (rx.stepTargets edge safe bus)
    (e.rxFrames (raiseSignal (sig k) x).stepNum)).2
  rw [Option.some.inj (ret.symm.trans bus.ram)] at bytes
  rw [eq]
  exact bytes.frame (by decide) (keep.mono fun _ hp => .inl hp)

end Kernel.Proofs.Direct.NicBar.LinkDisable
