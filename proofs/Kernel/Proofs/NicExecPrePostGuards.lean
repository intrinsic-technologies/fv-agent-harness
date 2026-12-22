import Kernel.Proofs.NicExecPrePostInputs
import Kernel.Proofs.DmaRunSafeBoot
import Kernel.Proofs.DmaRunPolling
import Kernel.Proofs.NicExecLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.World
open DmaRun (AcqCheck PollReady)
open RunIngress (BootCheck BootInputsAt)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x y : PlatformState} {k j : Nat} {o : StepObs} {m : Ram} {P : Check}

omit [Kernel.Proofs.NetworkConfig] in
theorem NoBuffers.guards (h : NoBuffers x) (step : Edge e sig k x y o)
    (guard : CommandEdge e sig k x y o) (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (safe : DmaRun.AdminGuard x.nic.cfg x.nic.dev m (e.nicInput x.stepNum)) :
    BootInputsAt e (raiseSignal (sig k) x) := by
  have events : Admin.CommandEvents (barEvents x.nic.cfg m) := by
    rw [(DmaRun.poll_result step ret).1]
    exact guard.events
  have cpu := guard.registers.cpu ret
  obtain ⟨prepare,service⟩ := h.idle.inputs (e.nicInput x.stepNum) events
    (h.admin.keep cpu) (h.aenq.keep cpu)
  have after := (h.idle.capture events).control (e.nicInput x.stepNum)
  have prepared := after.same
    (Admin.prepared_device x.nic.cfg x.nic.dev m (e.nicInput x.stepNum) after.idle)
  obtain ⟨t,bus,_,_⟩ := retired_iff.mp step
  apply BootInputsAt.of_raised bus
  rw [Option.some.inj (bus.ram.symm.trans ret)]
  exact ⟨prepare,.inr ⟨prepared.idle.tail,prepared.idle.pending⟩,service,safe⟩

theorem Quiet.acqSpan (path : Span e sig (Quiet w e sig) k x j y)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) :
    Span e sig (AcqCheck e sig) k x j y := by
  refine (path.fold (fun l a => a.nic.cfg.dma = c6iMetalLayout.nicDma ∧
    Span e sig (AcqCheck e sig) k x l a) ⟨dma,.zero _ _⟩ ?_).2
  rintro l a b obs ⟨pinning,prior⟩ edge q
  obtain ⟨r,ret,fr⟩ := q.retired
  refine ⟨by rw [edge.timing.2.2.1,pinning],prior.snoc edge
    ⟨q.tracked.quiet.2.2,r,ret,fr.mono ?_⟩⟩
  rintro p (hp | hp)
  · left
    rwa [pinning]
  · exact .inr (hp.bar a.nic.cfg)

omit [Kernel.Proofs.NetworkConfig] in
theorem NoBuffers.coverPoll (h : NoBuffers x)
    (ready : PollReady x.nic.cfg x.nic.dev x.cpu.external)
    (path : Span e sig (AcqCheck e sig) k x j y) :
    Span e sig (BootCheck e sig) k x j y := by
  refine (path.fold (fun l a => NoBuffers a ∧ PollReady a.nic.cfg a.nic.dev a.cpu.external ∧
    Span e sig (BootCheck e sig) k x l a) ⟨h,ready,.zero _ _⟩ ?_).2.2
  rintro l a b obs ⟨pre,poll,prior⟩ edge chk
  obtain ⟨r,ret,_⟩ := chk.2
  obtain ⟨fr,regs⟩ := chk.cpu ret
  have cmd : CommandEdge e sig l a b obs := ⟨.quiet chk.1,r,ret,regs⟩
  have events := (DmaRun.poll_result edge ret).1.trans chk.1
  have safe := (poll.frame fr regs).safeAdmin
  exact ⟨(pre.edge edge cmd).1,(poll.step pre.dma edge chk ret).2.2,
    prior.snoc edge (pre.guards edge cmd ret (DmaRun.AdminGuard.quiet events safe))⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem NoBuffers.coverFree (h : NoBuffers x) (free : x.nic.dev.ctrl.adminTail = none)
    (path : Span e sig P k x j y)
    (passive : ∀ {l a b obs}, P l a b obs → obs.mmioWrites = [] ∧ CommandEdge e sig l a b obs) :
    NoBuffers y ∧ y.nic.dev.ctrl.adminTail = none ∧ y.nic.dev.adminHead = x.nic.dev.adminHead ∧
      Span e sig (BootCheck e sig) k x j y := by
  apply path.fold (fun l a => NoBuffers a ∧ a.nic.dev.ctrl.adminTail = none ∧
    a.nic.dev.adminHead = x.nic.dev.adminHead ∧ Span e sig (BootCheck e sig) k x l a)
    ⟨h,free,rfl,.zero _ _⟩
  rintro l a b obs ⟨pre,empty,head,prior⟩ edge chk
  obtain ⟨silent,cmd⟩ := passive chk
  obtain ⟨r,ret,cpu⟩ := cmd.cpu
  have events := (DmaRun.poll_result edge ret).1.trans silent
  have safe : DmaRun.SafeAdmin a.nic.dev r := by
    intro t hit
    rw [empty] at hit
    contradiction
  let s := beginStep a.nic.cfg a.nic.dev r
  let i := e.nicInput (raiseSignal (sig l) a).stepNum
  have after := Admin.serviceDevice edge ret
  rw [(raised_fields (sig l) a).1,silent,List.foldl_nil] at after
  have idle : DmaRun.BootIdle s.nic := ⟨pre.read,empty,pre.tail,pre.txPending⟩
  have update := (FlowCert.idleControl s i pre.dma idle (pre.aenq.keep cpu)).1
  have current : Admin.Inactive (serviceControl s i).nic := by
    rw [update]
    exact ⟨pre.read,pre.tail,pre.txPending,pre.pool,pre.pending⟩
  have eq := (after current).trans update
  refine ⟨(pre.edge edge cmd).1,?_,?_,
    prior.snoc edge (pre.guards edge cmd ret (DmaRun.AdminGuard.quiet events safe))⟩
  · rw [eq]
    exact empty
  · rw [eq]
    exact head

end Kernel.Proofs.Direct.NicExec
