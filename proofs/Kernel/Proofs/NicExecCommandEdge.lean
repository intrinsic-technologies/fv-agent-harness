import Kernel.Proofs.NicExecPrePostControl

namespace Kernel.Proofs.Direct.NicExec
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open NicBar (ConfigBytes)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure CommandEdge (e : PlatformEnv) (sig : SignalSchedule) (k : Nat)
    (x _y : PlatformState) (o : StepObs) : Prop where
  events : Admin.CommandEvents o.mmioWrites
  cpu : ∃ m, retiredMemory e (raiseSignal (sig k) x) = some m ∧
    Frame ConfigBytes x.cpu.external m

namespace CommandEdge

variable {e : PlatformEnv} {sig : SignalSchedule} {k : Nat} {x y : PlatformState}
  {o : StepObs} {off : Nat} {v : BitVec 32} {val : UInt32}

theorem registers (p : CommandEdge e sig k x y o) : EgressRun.RegisterStep e sig k x y o :=
  ⟨p.events.noReset,p.cpu⟩

theorem quiet (silent : o.mmioWrites = [])
    (bar : ∃ m, retiredMemory e (raiseSignal (sig k) x) = some m ∧
      Frame x.nic.cfg.bar0Range.contains x.cpu.external m) :
    CommandEdge e sig k x y o := by
  obtain ⟨m,ret,fr⟩ := bar
  exact ⟨.quiet silent,m,ret,fr.mono fun _ hp => hp.bar x.nic.cfg⟩

theorem store (loc : off = Reg.aqDb ∨ off = Reg.aenqHead)
    (events : Admin.CommandEvents o.mmioWrites)
    (ret : retiredMemory e (raiseSignal (sig k) x) = some (NicBar.store x.cpu.external off v)) :
    CommandEdge e sig k x y o := by
  have other : NicBar.OtherWord off := by
    rcases loc with rfl | rfl <;> unfold NicBar.OtherWord <;> decide
  exact ⟨events,_,ret,(NicBar.control_store _ v other).mono fun _ hp => .inl hp⟩

theorem door (loc : off = Reg.aqDb ∨ off = Reg.aenqHead)
    (event : o.mmioWrites = [⟨off,val⟩])
    (ret : retiredMemory e (raiseSignal (sig k) x) = some (NicBar.store x.cpu.external off v)) :
    CommandEdge e sig k x y o := by
  refine store loc ?_ ret
  rw [event]
  intro ev hit
  obtain rfl := List.mem_singleton.mp hit
  exact loc

end CommandEdge

end Kernel.Proofs.Direct.NicExec
