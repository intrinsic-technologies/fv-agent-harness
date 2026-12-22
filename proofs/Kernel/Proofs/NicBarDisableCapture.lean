import Kernel.Proofs.NicBarDisableDoorbell
import Kernel.Proofs.DmaRunPollReady

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Spec.Execution
open FlowCert (disableBytes)
open NicAdmin (AqBytes wire)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {o : StepObs}

theorem Request.captureReady (pre : Request x.nic.dev)
    (rx : RunService.Active e sig b 0 [] k x) (free : x.nic.dev.ctrl.adminTail = none)
    (edge : Edge e sig k x y o)
    (ret : retiredMemory e (raiseSignal (sig k) x) = some (store x.cpu.external Reg.aqDb 11))
    (event : o.mmioWrites = [⟨Reg.aqDb,11⟩])
    (bytes : AqBytes (store x.cpu.external Reg.aqDb 11) 10 (wire 10 disableBytes)) :
    let s := DmaRun.captureStep x.nic.cfg x.nic.dev (store x.cpu.external Reg.aqDb 11)
    DmaRun.PollReady x.nic.cfg s.nic s.ram := by
  let m := store x.cpu.external Reg.aqDb 11
  have bar : barEvents x.nic.cfg m = o.mmioWrites := (DmaRun.poll_result edge ret).1
  have safe := rx.scheduled.disable edge ret pre.head bytes
  have before : RunService.Programmed x.nic.cfg x.nic.dev m :=
    rx.programmed.frame (safe.register.cpu ret) (fun busy => (busy free).elim)
  have captured := before.capture (by rw [bar]; exact safe.register.1)
    (by rw [bar]; exact safe.read) (by
      rw [bar]
      exact fun u hu hit => safe.publish u hu hit _ ret)
  have active : x.nic.dev.resetting = false := by
    obtain ⟨_,run⟩ := rx
    exact run.enabled.1
  let s := DmaRun.captureStep x.nic.cfg x.nic.dev m
  have eq : s.nic = FlowCert.armAdmin x.nic.dev 11 := by
    simp only [s,DmaRun.captureStep,bar,event,List.foldl_cons,List.foldl_nil]
    exact (FlowCert.adminHandle (beginStep x.nic.cfg x.nic.dev m) 11 active free
      before.admin pre.openAQ).1
  change DmaRun.PollReady x.nic.cfg s.nic s.ram
  refine .live ⟨?_,captured,?_,?_⟩
  · rw [eq]
    intro tail hit
    change tail = x.nic.dev.adminHead + 1
    rw [pre.head]
    exact (Option.some.inj hit).symm
  · rw [eq]
    exact rx.rxReady.toProgrammed.keep rfl rfl
  · rw [eq]
    exact rx.rxReady.cqId

end Kernel.Proofs.Direct.NicBar.LinkDisable
