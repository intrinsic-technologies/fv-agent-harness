import Kernel.Proofs.NicExecPrePostInputs
import Kernel.Proofs.EgressRunCqPrepare
import Kernel.Proofs.EgressRunStartup
import Kernel.Proofs.FlowCertAdminCoverage

namespace Kernel.Proofs.Direct.NicAdmin.Submit.AdminPages
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees EgressRun
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {e : PlatformEnv} {sig : SignalSchedule} {x y : PlatformState}
  {i : Nat} {o : StepObs}

theorem service (e : PlatformEnv) (t : BusCpu)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (idle : Unposted x.nic.dev)
    (quiet : barEvents x.nic.cfg t.external.ram = [])
    (prepare : DmaRun.PrepareTargets x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum))
    (targets : RxPost.Targets x.nic.cfg
      (applyBar0Writes x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum)).nic) :
    let y := (complete e x t).1
    Unposted y.nic.dev ∧ Frame CqBytes t.external.ram y.cpu.external := by
  let u := e.nicInput x.stepNum
  let a := prepared x.nic.cfg x.nic.dev t.external.ram u
  let io := applyBar0Writes x.nic.cfg x.nic.dev t.external.ram u
  have ready : Unposted a.nic := (idle.prepare u (by simp [quiet])).1
  have same : serviceTx a u = a := by
    have tail : a.nic.ctrl.txTail = none := ready.1
    have empty : a.nic.ctrl.txPending = [] := ready.2.1
    simp only [serviceTx,tail,completeTx,empty]
  have mem : Frame CqBytes t.external.ram io.ram := by
    change Frame CqBytes _ (serviceTx a u).ram
    rw [same]
    exact CqKept.prepare _ _ u dma prepare
  have pre : Unposted io.nic := by
    change Unposted (serviceTx a u).nic
    rw [same]
    exact ready
  exact ⟨pre.async (DmaRun.async_frame x.nic.cfg io.nic io.ram (e.rxFrames x.stepNum) u),
    mem.trans (CqKept.async io.nic io.ram (e.rxFrames x.stepNum) u dma targets)⟩

theorem step (edge : Edge e sig i x y o) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (idle : Unposted x.nic.dev) (quiet : o.mmioWrites = [])
    (cpu : ∃ m, retiredMemory e (raiseSignal (sig i) x) = some m ∧ Frame CqBytes x.cpu.external m)
    (guard : RunIngress.BootInputsAt e (raiseSignal (sig i) x)) :
    Unposted y.nic.dev ∧ Frame CqBytes x.cpu.external y.cpu.external := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp edge
  obtain ⟨m,ret,fr⟩ := cpu
  rw [← Option.some.inj (bus.ram.symm.trans ret)] at fr
  have same := (raised_fields (sig i) x).1
  obtain ⟨post,svc⟩ := service (x := raiseSignal (sig i) x) e t
    (by rw [same,dma]) (by rw [same]; exact idle) quiet (guard.prepare bus) (guard.inputs bus).targets
  exact ⟨post,fr.trans svc⟩

theorem quietService (e : PlatformEnv) (t : BusCpu)
    (pre : FlowCert.AdminQuiet x) (idle : Unposted x.nic.dev)
    (quiet : barEvents x.nic.cfg t.external.ram = [])
    (bar : Frame x.nic.cfg.bar0Range.contains x.cpu.external t.external.ram) :
    let y := (complete e x t).1
    Unposted y.nic.dev ∧ Frame CqBytes t.external.ram y.cpu.external := by
  have cfg : Frame NicBar.ConfigBytes x.cpu.external t.external.ram :=
    bar.mono fun _ hp => hp.bar x.nic.cfg
  exact service e t pre.dma idle quiet (pre.prepare _ quiet cfg) (pre.inputs _ quiet cfg).targets

end Kernel.Proofs.Direct.NicAdmin.Submit.AdminPages

namespace Kernel.Proofs.Direct.EgressRun.RssCq
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem cqTick (e : PlatformEnv) {a : PlatformState} {t : BusCpu}
    (pre : NicExec.NoBuffers a) (idle : Unposted a.nic.dev)
    (quiet : barEvents a.nic.cfg t.external.ram = [])
    (bar : Frame a.nic.cfg.bar0Range.contains a.cpu.external t.external.ram) :
    Unposted (Direct.complete e a t).1.nic.dev ∧
      Frame CqBytes t.external.ram (Direct.complete e a t).1.cpu.external := by
  have cfg : Frame NicBar.ConfigBytes a.cpu.external t.external.ram :=
    bar.mono fun _ hp => hp.bar a.nic.cfg
  obtain ⟨prepare,inputs⟩ := pre.idle.inputs (e.nicInput a.stepNum) (.quiet quiet)
    (pre.admin.keep cfg) (pre.aenq.keep cfg)
  exact NicAdmin.Submit.AdminPages.service e t pre.dma idle quiet prepare inputs.targets

end Kernel.Proofs.Direct.EgressRun.RssCq
