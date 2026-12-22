import Kernel.Proofs.DmaRunPollBoot
import Kernel.Proofs.DmaRunPollInputs
import Kernel.Proofs.DmaRunPollLive

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {cfg : Ena.Config} {m n : Ram} {d : Ena.Device} {e : PlatformEnv}
  {sig : SignalSchedule} {x y : PlatformState} {k : Nat} {o : StepObs}

inductive PollReady (cfg : Ena.Config) (d : Ena.Device) (m : Ram) : Prop
  | early (p : EarlyPoll cfg d m)
  | boot (p : BootPoll cfg d m)
  | live (p : LivePoll cfg d m)

theorem LivePoll.idle (empty : d.ctrl.adminTail = none) (program : RunService.Programmed cfg d m)
    (rx : RxPost.Programmed d) (ids : RunService.RxId d) : LivePoll cfg d m := by
  refine ⟨?_,program,rx,ids⟩
  intro tail hit
  rw [empty] at hit
  contradiction

theorem PollReady.single (p : PollReady cfg d m) : SingleAdmin d := by
  cases p with
  | early a => exact a.single
  | boot a => exact a.single
  | live a => exact a.single

theorem PollReady.admin (p : PollReady cfg d m) : NicBar.AdminRegs cfg m := by
  cases p with
  | early a => exact a.admin
  | boot a => exact a.admin
  | live a => exact a.program.admin

theorem PollReady.frame (p : PollReady cfg d m) (inputs : Frame c6iMetalLayout.nicDma.contains m n)
    (regs : Frame NicBar.ConfigBytes m n) : PollReady cfg d n := by
  cases p with
  | early a => exact .early (a.frame (inputs.mono input_dma) regs)
  | live a => exact .live (a.frame (inputs.mono input_dma) regs)
  | boot a =>
    apply PollReady.boot
    refine a.frame (inputs.mono ?_) regs
    intro p hp
    change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
    unfold FlowCert.AdminInput Window at hp
    omega

theorem PollReady.service (p : PollReady cfg (captureStep cfg d m).nic (captureStep cfg d m).ram)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input) (f : Option ByteArray)
    (safe : ∀ u ∈ barEvents cfg m, u.offset ≠ Reg.devCtl) :
    let io := applyBar0Writes cfg d m i
    let out := deliverAsyncRx cfg io.nic io.ram f i
    ServiceTargets cfg d m i ∧ PollReady cfg out.nic out.ram := by
  cases p with
  | early a => exact (a.service dma i f safe).imp_right PollReady.early
  | boot a => exact (a.service dma i f safe).imp_right PollReady.boot
  | live a => exact (a.service dma i f safe).imp_right PollReady.live

theorem poll_result (edge : Edge e sig k x y o)
    (ret : retiredMemory e (raiseSignal (sig k) x) = some m) :
    let i := e.nicInput x.stepNum
    let io := applyBar0Writes x.nic.cfg x.nic.dev m i
    let out := deliverAsyncRx x.nic.cfg io.nic io.ram (e.rxFrames x.stepNum) i
    barEvents x.nic.cfg m = o.mmioWrites ∧ y.nic.cfg = x.nic.cfg ∧
      y.nic.dev = out.nic ∧ y.cpu.external = out.ram := by
  obtain ⟨t,step,rfl,rfl⟩ := retired_iff.mp edge
  have eq : (raiseSignal (sig k) x).nic = x.nic := (raised_fields _ _).1
  have clock : (raiseSignal (sig k) x).stepNum = x.stepNum := (raised_fields _ _).2.2.1
  rw [← eq,← clock,← Option.some.inj (step.ram.symm.trans ret)]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem LivePoll.edge (p : LivePoll x.nic.cfg x.nic.dev m)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (edge : Edge e sig k x y o)
    (ret : retiredMemory e (raiseSignal (sig k) x) = some m) (empty : o.mmioWrites = []) :
    ServiceTargets x.nic.cfg x.nic.dev m (e.nicInput x.stepNum) ∧
      LivePoll y.nic.cfg y.nic.dev y.cpu.external := by
  obtain ⟨ev,config,dev,mem⟩ := poll_result edge ret
  have quiet := ev.trans empty
  have now : LivePoll x.nic.cfg (captureStep x.nic.cfg x.nic.dev m).nic
      (captureStep x.nic.cfg x.nic.dev m).ram := by
    simp only [captureStep,quiet,List.foldl_nil]
    exact p
  rw [config,dev,mem]
  exact now.service dma _ _ (by simp [quiet])

theorem PollReady.edge (p : PollReady x.nic.cfg x.nic.dev m)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) (edge : Edge e sig k x y o)
    (ret : retiredMemory e (raiseSignal (sig k) x) = some m) (empty : o.mmioWrites = []) :
    ServiceTargets x.nic.cfg x.nic.dev m (e.nicInput x.stepNum) ∧
      PollReady y.nic.cfg y.nic.dev y.cpu.external := by
  obtain ⟨ev,config,dev,mem⟩ := poll_result edge ret
  have quiet := ev.trans empty
  have now : PollReady x.nic.cfg (captureStep x.nic.cfg x.nic.dev m).nic
      (captureStep x.nic.cfg x.nic.dev m).ram := by
    simp only [captureStep,quiet,List.foldl_nil]
    exact p
  rw [config,dev,mem]
  exact now.service dma _ _ (by simp [quiet])

end Kernel.Proofs.Direct.DmaRun
