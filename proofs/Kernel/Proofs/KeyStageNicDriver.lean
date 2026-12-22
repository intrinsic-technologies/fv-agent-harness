import Kernel.Proofs.KeyStageNic
import Kernel.Proofs.NicExecFlagPlan
import Kernel.Proofs.NicAdminProbeSchedule
import Kernel.Proofs.KeyStagePairCold

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

open KeyHandoff

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d : PlatformState} {i j : Nat} {o : StepObs} {t : BusCpu}

theorem FlowCert.DmaSupport.offStaging (p : Addr) (h : FlowCert.DmaSupport p) :
    ¬ Console.Staging p := by
  rcases h with low | dma
  · exact Console.Staging.off_region p (.inl low)
  intro hit
  have hw := dma.bounds
  have hs := hit.bounds
  omega

theorem FlowCert.DmaUniform.staging (h : FlowCert.DmaUniform e a t) (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (edge : Kernel.Proofs.Checked.Platform.step e a = .next d o) : Console.StagingStep e a d o := by
  obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (edge.symm.trans h.1.retire)
  exact Console.StagingStep.ofReplay hw dma bar h.1
    (fun _ same => h.replay FlowCert.DmaSupport.offStaging same)

variable [Kernel.Proofs.NetworkConfig]

theorem FlowCert.Tracked.staging (h : FlowCert.Tracked w e sig i a d o) (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (edge : Edge e sig i a d o) : Console.StagingStep e (raiseSignal (sig i) a) d o := by
  have nic := (raised_fields (sig i) a).1
  cases h.evidence with
  | enter trip =>
    exact Console.StagingStep.ofUniform hw (by rw [nic,dma]) (by rw [nic,bar])
      trip.uniformEnter edge
  | leave trip =>
    exact Console.StagingStep.ofUniform hw (by rw [nic,dma]) (by rw [nic,bar])
      trip.uniformLeave edge
  | ordinary ready back clear path mt =>
    cases path with
    | @issue _ _ _ pc op site ip guard _ =>
      let y := raiseSignal (sig i) a
      have live := ready.raise (sig i)
      have same := mt
      rw [← view_raise (sig i) a] at same
      have rip : y.cpu.RIP = pc := same.pc.trans ip
      rcases site with reg | store
      · obtain ⟨_,issued⟩ := live.issue clear (rip.symm ▸ reg) (reg.stable same guard).1
        exact Console.StagingStep.ofUniform hw live.dma live.bar issued.uniform edge
      · have backed : FlowCert.DmaBacked y.cpu.external := by
          rw [(raised_fields (sig i) a).2.2.2.2.1]
          exact back
        have site' : FlowCert.DmaSite y.cpu.RIP op := rip.symm ▸ store
        obtain ⟨_,u,_,_⟩ := site'.issue live clear backed (store.stable same guard).1
          (sampleAt (input e y) op.bytes.length y.tsc)
        exact u.staging hw live.dma live.bar edge

theorem FlowCert.Guarded.staging (h : FlowCert.Guarded w e sig i a d o) (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (edge : Edge e sig i a d o) : Console.StagingStep e (raiseSignal (sig i) a) d o :=
  h.1.staging hw dma bar edge

theorem NicAdmin.LoadCheck.staging (h : NicAdmin.LoadCheck w e sig i a d o) (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (edge : Edge e sig i a d o) : Console.StagingStep e (raiseSignal (sig i) a) d o := by
  rcases h with pause | ⟨_,_,load⟩
  · exact pause.quiet.staging hw dma bar edge
  · obtain ⟨_,issue,_⟩ := load.issued
    have live := load.before.raise (sig i)
    exact issue.uniform.staging hw live.dma live.bar edge

theorem NicAdmin.ReadCheck.staging (h : NicAdmin.ReadCheck w e sig i a d o) (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (edge : Edge e sig i a d o) : Console.StagingStep e (raiseSignal (sig i) a) d o := by
  rcases h with chk | chk | chk | chk <;> exact chk.staging hw dma bar edge

theorem NicExec.AdminCheck.staging (h : NicExec.AdminCheck w e sig i a d o) (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (edge : Edge e sig i a d o) : Console.StagingStep e (raiseSignal (sig i) a) d o := by
  rcases h with chk | chk | chk <;> exact chk.staging hw dma bar edge

theorem NicExec.ClearStep.staging (h : NicExec.ClearStep w e sig i a d o) (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (edge : Edge e sig i a d o) : Console.StagingStep e (raiseSignal (sig i) a) d o :=
  h.1.staging hw dma bar edge

theorem NicExec.StopStep.staging (h : NicExec.StopStep w e sig i a d o) (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (edge : Edge e sig i a d o) : Console.StagingStep e (raiseSignal (sig i) a) d o := by
  rcases h with chk | chk <;> exact chk.staging hw dma bar edge

theorem NicExec.FlagStep.staging {pc : Addr} {v : BitVec 32}
    (h : NicExec.FlagStep w e sig pc v i a d o) (hw : valid w)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : a.nic.cfg.mmioBase = w.nicMmioBase)
    (edge : Edge e sig i a d o) : Console.StagingStep e (raiseSignal (sig i) a) d o := by
  obtain ⟨_,issue⟩ := h.uniform
  have nic := (raised_fields (sig i) a).1
  exact Console.StagingStep.ofUniform hw (by rw [nic,dma]) (by rw [nic,bar]) issue edge

end Kernel.Proofs.Direct
