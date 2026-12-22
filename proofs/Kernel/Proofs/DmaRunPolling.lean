import Kernel.Proofs.DmaRunMarkers
import Kernel.Proofs.DmaRunPollInputs
import Kernel.Proofs.DmaRunPollReady

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {e : PlatformEnv} {sig : SignalSchedule}
  {x y : PlatformState} {k j h : Nat} {o : StepObs} {m : Ram}

theorem PollReady.step (ready : PollReady x.nic.cfg x.nic.dev x.cpu.external)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (edge : Edge e sig k x y o)
    (chk : AcqCheck e sig k x y o) (ret : retiredMemory e (raiseSignal (sig k) x) = some m) :
    AcqStep x.nic.dev m y.nic.dev y.cpu.external ∧ Frame InputByte m y.cpu.external ∧
      PollReady y.nic.cfg y.nic.dev y.cpu.external := by
  obtain ⟨fr,regs⟩ := chk.cpu ret
  have pre := ready.frame fr regs
  obtain ⟨targets,after⟩ := pre.edge dma edge ret chk.1
  exact ⟨acq_edge dma edge ret chk.events targets,inputs_edge dma edge ret targets,after⟩

theorem LivePoll.through (ready : LivePoll x.nic.cfg x.nic.dev x.cpu.external)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (path : Span e sig (AcqCheck e sig) k x j y) :
    y.nic.cfg.dma = c6iMetalLayout.nicDma ∧ LivePoll y.nic.cfg y.nic.dev y.cpu.external := by
  apply path.fold (fun _ z => z.nic.cfg.dma = c6iMetalLayout.nicDma ∧
    LivePoll z.nic.cfg z.nic.dev z.cpu.external) ⟨dma,ready⟩
  rintro _ a b obs ⟨pinning,prev⟩ edge chk
  obtain ⟨_,ret,_⟩ := chk.2
  obtain ⟨fr,regs⟩ := chk.cpu ret
  have now := prev.frame (fr.mono input_dma) regs
  exact ⟨by rw [edge.timing.2.2.1,pinning],(now.edge pinning edge ret chk.1).2⟩

structure Polling (h : Nat) (x : PlatformState) : Prop where
  dma : x.nic.cfg.dma = c6iMetalLayout.nicDma
  small : h < 13
  request : ReadId h x.cpu.external
  poll : Poll h x.nic.dev x.cpu.external
  ready : PollReady x.nic.cfg x.nic.dev x.cpu.external

theorem Polling.edge (p : Polling h x) (edge : Edge e sig k x y o)
    (chk : AcqCheck e sig k x y o) : Polling h y := by
  obtain ⟨_,ret,_⟩ := chk.2
  obtain ⟨fr,regs⟩ := chk.cpu ret
  obtain ⟨step,inputs,after⟩ := p.ready.step p.dma edge chk ret
  have req := p.request.frame (fr.mono input_dma)
  have now := p.poll.frame (z := x.nic.dev) rfl (fr.mono acq_dma)
  exact ⟨by rw [edge.timing.2.2.1,p.dma],p.small,req.frame inputs,
    now.step step p.small req (p.ready.admin.keep regs) p.ready.single,after⟩

theorem Polling.through (p : Polling h x) (path : Span e sig (AcqCheck e sig) k x j y) :
    Polling h y :=
  path.fold (fun _ z => Polling h z) p fun _ _ _ _ prev edge chk => prev.edge edge chk

theorem PollReady.through (ready : PollReady x.nic.cfg x.nic.dev x.cpu.external)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (path : Span e sig (AcqCheck e sig) k x j y) :
    y.nic.cfg.dma = c6iMetalLayout.nicDma ∧ PollReady y.nic.cfg y.nic.dev y.cpu.external := by
  apply path.fold (fun _ z => z.nic.cfg.dma = c6iMetalLayout.nicDma ∧
    PollReady z.nic.cfg z.nic.dev z.cpu.external) ⟨dma,ready⟩
  rintro _ a b obs ⟨pinning,prev⟩ edge chk
  obtain ⟨_,ret,_⟩ := chk.2
  exact ⟨by rw [edge.timing.2.2.1,pinning],(prev.step pinning edge chk ret).2.2⟩

theorem acq_through (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (empty : x.nic.dev.ctrl.adminTail = none) (path : Span e sig (AcqCheck e sig) k x j y)
    (ready : PollReady x.nic.cfg x.nic.dev x.cpu.external) :
    adminView y.nic.dev = adminView x.nic.dev ∧
    Frame AcqArea x.cpu.external y.cpu.external ∧ Frame InputByte x.cpu.external y.cpu.external := by
  have out := path.fold (fun _ z => z.nic.cfg.dma = c6iMetalLayout.nicDma ∧
      PollReady z.nic.cfg z.nic.dev z.cpu.external ∧ adminView z.nic.dev = adminView x.nic.dev ∧
      Frame AcqArea x.cpu.external z.cpu.external ∧ Frame InputByte x.cpu.external z.cpu.external)
      ⟨dma,ready,rfl,.refl _,.refl _⟩ (by
    rintro _ a b obs ⟨pinning,prev,same,acq,inputs⟩ edge chk
    obtain ⟨_,ret,_⟩ := chk.2
    have fr := (chk.cpu ret).1
    have tail := congrArg (fun d => d.ctrl.adminTail) same
    obtain ⟨step,keep,post⟩ := prev.step pinning edge chk ret
    obtain ⟨eq,after⟩ := step.idle (tail.trans empty)
    exact ⟨by rw [edge.timing.2.2.1,pinning],post,eq.trans same,
      acq.trans ((fr.mono acq_dma).trans after),inputs.trans ((fr.mono input_dma).trans keep)⟩)
  exact out.2.2

theorem Answer.through (ans : Answer h x.nic.dev x.cpu.external)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (path : Span e sig (AcqCheck e sig) k x j y)
    (ready : PollReady x.nic.cfg x.nic.dev x.cpu.external) :
    Answer h y.nic.dev y.cpu.external ∧ Frame AcqArea x.cpu.external y.cpu.external := by
  obtain ⟨i,hdr⟩ := ans
  obtain ⟨same,fr,_⟩ := acq_through dma hdr.tail path ready
  exact ⟨Answer.frame ⟨i,hdr⟩ same fr,fr⟩

end Kernel.Proofs.Direct.DmaRun
