import Kernel.Proofs.FlowCertAdminQuiet
import Kernel.Proofs.RunIngressInputs

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {x : PlatformState}

theorem AdminQuiet.prepare (pre : AdminQuiet x) (i : Ena.Input) {m : Ram}
    (quiet : barEvents x.nic.cfg m = [])
    (bar : Frame NicBar.ConfigBytes x.cpu.external m) :
    DmaRun.PrepareTargets x.nic.cfg x.nic.dev m i := by
  let s := beginStep x.nic.cfg x.nic.dev m
  have cap : DmaRun.captureStep x.nic.cfg x.nic.dev m = s := by
    rw [DmaRun.captureStep,quiet,List.foldl_nil]
  have read : NicBar.readPhase s i = s := by
    have h : s.nic.ctrl.readRequest = none := pre.idle.read
    simp only [NicBar.readPhase,h]
  have admin : NicBar.adminPhase s i = s := by
    have h : s.nic.ctrl.adminTail = none := pre.idle.admin
    simp only [NicBar.adminPhase,h]
  have regs := pre.aenq.keep bar
  constructor
  · rw [cap]
    exact ⟨.inl pre.idle.read,by rw [read]; exact .inl pre.idle.admin,
      by rw [read,admin]; exact .inl regs⟩
  · have same := (idleControl s i pre.dma pre.idle regs).1
    rw [cap,same]
    intro c q pending rx
    rcases pre.rx with empty | posted
    · have impossible := empty.2.symm.trans pending
      contradiction
    · exact posted.queue q rx

theorem AdminQuiet.prepared (pre : AdminQuiet x) (i : Ena.Input) {m : Ram}
    (quiet : barEvents x.nic.cfg m = [])
    (bar : Frame NicBar.ConfigBytes x.cpu.external m) :
    DmaRun.BootIdle (prepareService x.nic.cfg x.nic.dev m i (barEvents x.nic.cfg m)).nic := by
  let s := beginStep x.nic.cfg x.nic.dev m
  let t := prepareService x.nic.cfg x.nic.dev m i (barEvents x.nic.cfg m)
  have regs := pre.aenq.keep bar
  let ctrl := serviceControl s i
  have active : DmaRun.BootIdle ctrl.nic := by
    rw [show ctrl.nic = _ from (idleControl s i pre.dma pre.idle regs).1]
    exact ⟨pre.idle.read,pre.idle.admin,pre.idle.tail,pre.idle.pending⟩
  have kept : t.nic = (finishRx ctrl i).nic := by
    unfold t
    rw [quiet]
    exact (DmaRun.repaired (finishRx ctrl i)
      [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).1
  have ready : DmaRun.BootIdle t.nic := by
    rw [kept]
    exact active.frame (DmaRun.finish_receive ctrl i).dev
  exact ready

theorem AdminQuiet.inputs (pre : AdminQuiet x) (i : Ena.Input) {m : Ram}
    (quiet : barEvents x.nic.cfg m = [])
    (bar : Frame NicBar.ConfigBytes x.cpu.external m) :
    RunIngress.ServiceInputs x.nic.cfg x.nic.dev m i := by
  have regs := pre.aenq.keep bar
  refine ⟨?_,?_,(pre.prepare i quiet bar).rx,?_,?_⟩
  · intro ev hit
    rw [quiet] at hit
    contradiction
  · have idle : (DmaRun.captureStep x.nic.cfg x.nic.dev m).nic.ctrl.adminTail = none := by
      rw [DmaRun.captureStep,quiet,List.foldl_nil]
      exact pre.idle.admin
    dsimp only
    rw [idle]
    simp
  · have ready := pre.prepared i quiet bar
    exact fun _ => EgressRun.ReadsTx.idle ready.tail ready.pending
  · have post := (quietAdminIo x.nic.cfg x.nic.dev m i pre.dma quiet pre.idle regs pre.rx).2.1
    exact post.elim (fun empty => .empty empty.1) (fun posted => posted.targets pre.dma)

end Kernel.Proofs.Direct.FlowCert
