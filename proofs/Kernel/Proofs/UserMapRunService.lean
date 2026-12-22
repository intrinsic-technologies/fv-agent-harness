import Kernel.Proofs.UserMapRunSelectedUnmap
import Kernel.Proofs.RunServiceExit
import Kernel.Proofs.EgressRunRegisterTrap
import Kernel.Proofs.RunServiceOrdinary
import Kernel.Proofs.RunServiceMarked
import Kernel.Proofs.UserMapRunVaPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunService (Marked CounterBytes DriverWord CpuDma)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j head : Nat}
variable {base b c : PlatformState} {o : StepObs} {s : Fin 16} {bp ret sp va : Addr} {x y : View}

theorem ReloadEvent.cpuDma (ev : ReloadEvent w e sig k b c o) : CpuDma e sig k b := by
  cases ev with
  | kernel p => exact .kernel p
  | trap p => exact .trap p
  | write p => exact .noStores p.replays p.log

theorem ReloadEvent.registerStep (ev : ReloadEvent w e sig k b c o) :
    EgressRun.RegisterStep e sig k b c o := by
  cases ev with
  | kernel p => exact .kernel p
  | trap p => exact .trap p
  | write p =>
    refine ⟨?_,RunService.cpu_frame p.replays ?_⟩
    · rw [p.live.quiet.2.2]
      intro _ hit
      contradiction
    · rw [p.log]
      intro _ _ hit
      contradiction

omit [Kernel.Proofs.NetworkConfig] in
theorem LiveUnmap.driver (post : LiveUnmap s bp ret x y) (h : UnmapCaller s bp ret x) :
    Frame DriverWord x.ram y.ram := by
  apply post.frame.mono
  intro p hp
  have input := hp.input
  obtain ⟨lo,hi⟩ := hp.range
  have := h.lo
  have := (SlotInit.bounds s 3 (by decide)).1
  have := count_nat s
  refine ⟨?_,input⟩
  unfold outsideReset leaves Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem LiveTranslation.driver (tr : LiveTranslation s va sp ret x y) (h : Lookup s va sp ret x) :
    Frame DriverWord x.ram y.ram := by
  apply tr.frame.mono
  intro p hp
  have input := hp.input
  have hi := hp.range.2
  have := h.lo
  have := h.save
  refine ⟨input,?_⟩
  unfold offStack Window
  omega

end Kernel.Proofs.Direct.UserMap
