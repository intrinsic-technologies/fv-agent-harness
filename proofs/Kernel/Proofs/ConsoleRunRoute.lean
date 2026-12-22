import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.ConsoleRunDriver
import Kernel.Proofs.RunGuardOrigin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {o : StepObs} {later : Invariant}

theorem requestSilent (p : Assembly.Here w e sig b k x) (h : RequestAt w e sig b k x)
    (code : RequestBytes x ∨ RequestNumber x)
    (actual : Edge e sig k x y o) : o.uartWrites = [] := by
  have src := h.user
  by_cases go : UserRun.TakeNmi (input e (raiseSignal (sig k) x))
  · obtain ⟨_,_,_,_,irq⟩ := RunNmi.atUserTrip src.cpu (UserRun.at_prefix p) go
    exact userSilent (irq.checked b src.cpu.ready.toSource) actual
  have pass : UserRun.CanFetch e (raiseSignal (sig k) x) := by
    apply RunNmi.canFetch (src.cpu.ready.toSource.raise _) go
    rcases sig k with _ | (_ | _) <;> exact h.single
  rw [← (actual.actual p.atIndex p.covered).2.2]
  rcases code with ⟨a0,a1,a2,a3,a4,_,_⟩ | ⟨_,b0,b1⟩
  · exact (src.cpu.mappedPid p pass src.system.device.boundary a0 a1 a2 a3 a4).2.1.uart
  · exact (src.cpu.mappedSyscall p pass ⟨src.cpu.ready.slot.root,src.current,src.runnable⟩
      src.system.roles src.system.device.boundary b0 b1).2.1.uart

theorem routeRule (d : Assembly.Driver (Route later))
    (other : ∀ {w e sig b k x y o}, Assembly.Here w e sig b k x →
      Assembly.Chosen FirstStop w e sig b k x → ¬ RequestBytes x →
      Edge e sig k x y o → o.uartWrites = [])
    (rest : ∀ {w e sig b k x y o}, Assembly.Here w e sig b k x → later w e sig b k x →
      Assembly.Stop w e sig b k x → Edge e sig k x y o →
      o.uartWrites = [] ∨ Report.Check Kernel.Proofs.selectedDestination w e sig b k x y o) :
    Rule pin Kernel.Proofs.selectedDestination Assembly.ConsoleInvariant := by
  apply driverRule d
  intro w e sig b k x y o p route cut actual
  cases route with
  | paging pg => exact .inl (pagingSilent p pg actual)
  | first start =>
    left
    by_cases code : RequestBytes x
    · exact requestSilent p (.start start) (.inl code) actual
    · exact other p start code actual
  | running h code => exact .inl (requestSilent p h code actual)
  | handler _ _ _ irq => exact .inl (userNmiSilent irq actual)
  | issued h => exact syscallAt h.issued actual
  | next h => exact rest p h cut actual

end Kernel.Proofs.Direct.Console
