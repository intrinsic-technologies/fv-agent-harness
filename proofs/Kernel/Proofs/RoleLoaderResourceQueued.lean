import Kernel.Proofs.SysTransitionPidCut
import Kernel.Proofs.DwordCompareWriteHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootLayout
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.DwordCompare.Write (Resources)
open SlotModel.SysTransition (IssuedCall PidStep Queued PidVisit)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d y : PlatformState} {j k l n : Nat} {i : Fin 16} {ip r : Addr} {o : StepObs}

theorem issuedPresent (call : UserRun.Issued w e sig b j a i n ip c) (q : Addr)
    (old : (peek a.cpu.external q).isSome) : (peek c.cpu.external q).isSome := by
  let x := raiseSignal (sig j) a
  let u := UserRun.callResult (input e x) n ip
  have ram : u.external.ram = x.cpu.external :=
    congrArg Uart.Bus.ram (UserRun.callResult_regs (input e x) n ip).2.1
  have same := ram.trans (raised_fields (sig j) a).2.2.2.2.1
  rw [call.result,Service.complete_byte]
  cases Service.lastStore (complete e x u).2.deviceJournal q with
  | some => rfl
  | none => exact same.symm ▸ old

theorem resourceIssued (res : Resources (traceWith e sig b j).cpu.external)
    (dma : FlowCert.DmaBacked (traceWith e sig b j).cpu.external)
    (call : IssuedCall w e sig b j i n ip) :
    Resources (traceWith e sig b (j+1)).cpu.external ∧
      FlowCert.DmaBacked (traceWith e sig b (j+1)).cpu.external :=
  ⟨res.issued call.call,fun p hp => issuedPresent call.call p (dma p hp)⟩

theorem resourcePidStep (hw : valid w) (res : Resources c.cpu.external)
    (dma : FlowCert.DmaBacked c.cpu.external) (edge : Edge e sig k c d o)
    (s : PidStep w e sig k c d o) :
    Resources d.cpu.external ∧ FlowCert.DmaBacked d.cpu.external := by
  have step := s.dispatch
  refine ⟨?_,RunService.replay_aperture edge step.replays dma⟩
  rcases step with p | q
  · have pass := p.passage
    exact res.keep (pass.inputs.mono fun _ hp => hp.records.input)
      (fun q _ => SlotModel.HighCert.replayPresent edge pass.replays q)
  · exact res.kernel hw edge q

theorem resourcePidSpan (hw : valid w) (res : Resources c.cpu.external)
    (dma : FlowCert.DmaBacked c.cpu.external)
    (path : Span e sig (PidStep w e sig) k c l d) :
    Resources d.cpu.external ∧ FlowCert.DmaBacked d.cpu.external :=
  path.fold (fun _ z => Resources z.cpu.external ∧ FlowCert.DmaBacked z.cpu.external) ⟨res,dma⟩
    fun _ _ _ _ old edge step => resourcePidStep hw old.1 old.2 edge step

theorem resourceQueued (hw : valid w) (_he : EnvValid c6iMetalLayout e)
    (res : Resources (traceWith e sig b j).cpu.external)
    (dma : FlowCert.DmaBacked (traceWith e sig b j).cpu.external)
    (call : IssuedCall w e sig b j i n ip)
    (path : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l y)
    (_queued : Queued w e (traceWith e sig b) j i r y) :
    Resources y.cpu.external ∧ FlowCert.DmaBacked y.cpu.external :=
  let start := resourceIssued res dma call
  resourcePidSpan hw start.1 start.2 path

theorem resourcePid (hw : valid w) (_he : EnvValid c6iMetalLayout e)
    (res : Resources (traceWith e sig b j).cpu.external)
    (dma : FlowCert.DmaBacked (traceWith e sig b j).cpu.external)
    (p : PidVisit w e sig b j n i ip l d) :
    Resources d.cpu.external ∧ FlowCert.DmaBacked d.cpu.external :=
  let start := resourceIssued res dma p.issued
  resourcePidSpan hw start.1 start.2 p.history

end Kernel.Proofs.Direct.BootLayout
