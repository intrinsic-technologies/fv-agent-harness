import Kernel.Proofs.DmaRunPollReady
import Kernel.Proofs.DmaRunPollService
import Kernel.Proofs.NetRunDestroyTrace

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {cfg : Ena.Config} {d : Ena.Device} {e : PlatformEnv} {sig : SignalSchedule}
  {x y : PlatformState} {o : StepObs} {k : Nat} {c : DestroyCommand} {m : Ram}

private theorem request_at (data : NetRun.Destroy.Bytes c m) :
    RunService.CommandAt c.index m (c.index+1) := by
  have ent : ringEntry enaAqBase 32 64 c.index = NetRun.Destroy.entry c := by
    cases c <;> rfl
  refine ⟨?_,NetRun.Destroy.wire c,by rw [ent]; exact data.read,?_⟩
  · cases c <;> decide
  · unfold RunService.Allowed
    cases c <;> decide +kernel

theorem LivePoll.issued (p : LivePoll cfg d m) (head : d.adminHead = c.index)
    (data : NetRun.Destroy.Bytes c m) : LivePoll cfg (post d c) m := by
  have tx := p.program.tx
  refine ⟨?_,⟨p.program.admin,p.program.aenq,⟨tx.queue,tx.latch,tx.stopped⟩,
    p.program.read,?_⟩,p.rx.keep rfl rfl,p.ids⟩
  · intro tail hit
    change tail = d.adminHead + 1
    rw [head]
    exact (Option.some.inj hit).symm
  · intro tail hit
    have val : c.index + 1 = tail := Option.some.inj hit
    change RunService.CommandAt d.adminHead m tail
    rw [head,← val]
    exact request_at data

theorem acq_admin_edge (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (edge : Edge e sig k x y o) (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (events : o.mmioWrites = [bell c]) (idle : x.nic.dev.resetting = false)
    (empty : x.nic.dev.ctrl.adminTail = none) (head : x.nic.dev.adminHead = c.index)
    (data : NetRun.Destroy.Bytes c m) (current : LivePoll x.nic.cfg x.nic.dev m) :
    ∃ a : Ena.Device, a.adminHead = c.index ∧ a.ctrl.failed = x.nic.dev.ctrl.failed ∧
      LivePoll x.nic.cfg a m ∧ AcqStep a m y.nic.dev y.cpu.external ∧
      Frame InputByte m y.cpu.external ∧ LivePoll y.nic.cfg y.nic.dev y.cpu.external := by
  obtain ⟨observed,config,dev,mem⟩ := poll_result edge ret
  have captured := observed.trans events
  have safe : ∀ u ∈ barEvents x.nic.cfg m, u.offset ≠ Reg.devCtl := by
    rw [captured]
    intro u hit
    rw [List.mem_singleton.mp hit]
    exact show Reg.aqDb ≠ Reg.devCtl by decide
  let a := captureStep x.nic.cfg x.nic.dev m
  have issued : a.nic.adminHead = c.index ∧ a.nic.ctrl.failed = x.nic.dev.ctrl.failed ∧
      LivePoll x.nic.cfg a.nic m := by
    simp only [a,captureStep,captured,List.foldl_cons,List.foldl_nil]
    cases condition : x.nic.dev.ctrl.wedged with
    | false =>
      rw [admin_handle (beginStep x.nic.cfg x.nic.dev m) c idle empty condition]
      exact ⟨head,rfl,current.issued head data⟩
    | true =>
      rw [admin_wedged (beginStep x.nic.cfg x.nic.dev m) c condition]
      exact ⟨head,rfl,current⟩
  have atCapture : LivePoll x.nic.cfg a.nic a.ram :=
    issued.2.2.frame (capture_inputs x.nic.cfg x.nic.dev m).2
      (EgressRun.capture_config x.nic.dev safe)
  let i := e.nicInput x.stepNum
  let f := e.rxFrames x.stepNum
  obtain ⟨targets,after⟩ := atCapture.service dma i f safe
  rw [config,dev,mem]
  exact ⟨a.nic,issued.1,issued.2.1,issued.2.2,AcqStep.captured dma i f rfl safe targets,
    (service_inputs dma targets f).2,after⟩

theorem bar_acq (m : Ram) {off : Nat} (bound : off+4 ≤ 0x2000) (v : BitVec 32) :
    Frame AcqArea m (NicBar.store m off v) := by
  intro p hp
  have hi : p.toNat < 0x1602800 := hp.2
  apply memStore_getElem?_of_ne
  intro i lt eq
  have same := congrArg BitVec.toNat eq
  rw [← BitVec.ofNat_add,addr_nat (by omega)] at same
  omega

end Kernel.Proofs.Direct.DmaRun
