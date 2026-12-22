import Kernel.Proofs.NicBarDisableState
import Kernel.Proofs.RunServiceTrigger

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open FlowCert (disableBytes)
open NicAdmin (AqBytes wire)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {start k h : Nat} {up : Bool} {o : StepObs}

theorem Request.captured (pre : Request x.nic.dev)
    (rx : RunService.Active e sig b 0 [] k x) (state : EventState h up x)
    (edge : Edge e sig k x y o)
    (ret : retiredMemory e (raiseSignal (sig k) x) = some (store x.cpu.external Reg.aqDb 11))
    (event : o.mmioWrites = [⟨Reg.aqDb,11⟩])
    (regs : AdminRegs x.nic.cfg x.cpu.external)
    (bytes : AqBytes (store x.cpu.external Reg.aqDb 11) 10 (wire 10 disableBytes)) :
    Effect h up x y o := by
  have cpu : Frame ControlMem x.cpu.external (store x.cpu.external Reg.aqDb 11) :=
    control_store _ _ (off := Reg.aqDb) (by unfold OtherWord; decide)
  obtain ⟨_,run⟩ := rx
  have posted : x.nic.dev.rx.map (·.posted) = some 32 := by rw [run.ring.queue]; rfl
  exact pre.bellOfQueue run.enabled.1 posted state edge ret event cpu regs bytes

theorem Request.startWatch (pre : Request x.nic.dev)
    (rx : RunService.Active e sig b 0 [] k x) (state : EventState h up x)
    (edge : Edge e sig k x y o)
    (ret : retiredMemory e (raiseSignal (sig k) x) = some (store x.cpu.external Reg.aqDb 11))
    (event : o.mmioWrites = [⟨Reg.aqDb,11⟩])
    (bytes : AqBytes (store x.cpu.external Reg.aqDb 11) 10 (wire 10 disableBytes))
    (cov : CoveredPrefix e sig b k)
    (history : EventHistory (traceWith e sig b) (obsWith e sig b) start k)
    (credit : x.nic.dev.ctrl.credits = h+16) :
    Watch e sig b start h up (k+1) y := by
  have safe := rx.scheduled.disable edge ret pre.head bytes
  have effect := pre.captured rx state edge ret event rx.admin bytes
  have after := (rx.edge edge safe).1
  exact effect.watch pre edge rx.scheduled.actual cov history credit after after.admin
    (wireAfter rx edge safe ret bytes)

end Kernel.Proofs.Direct.NicBar.LinkDisable
