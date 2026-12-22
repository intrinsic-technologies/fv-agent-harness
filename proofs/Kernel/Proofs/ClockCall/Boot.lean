import Kernel.Proofs.ClockPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Calibration
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

structure BootReading (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (m : Nat) : Prop where
  kernel : ∀ t ≤ m, (traceWith e sig b t).cpu.CPL = 0
  next : (traceWith e sig b (m+1)).cpu.RIP = 0x2074f2

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {m l : Nat}

theorem bootReading (boot : Booted pin w e b) (path : Nmi.Path w e sig b l)
    (lt : m < l) (stamp : Clock.Timestamp e sig b m) : BootReading e sig b m := by
  refine ⟨fun t le => ((Nmi.cold path).sub (Nat.le_trans le (Nat.le_of_lt lt))).ring boot,?_⟩
  have pc : (raiseSignal (sig m) (traceWith e sig b m)).cpu.RIP = 0x2074f0 :=
    (raised_fields (sig m) (traceWith e sig b m)).2.2.2.2.2.1.trans stamp.pc
  cases (Nmi.atStep path lt).replay with
  | enter _ _ pending => exact (stamp.clear pending).elim
  | leave paused =>
    have bad : (0x2074f0 : Addr) = 0x207290 := pc.symm.trans paused.rip
    contradiction
  | issue proof =>
    have issued := Verified.issue Clock.ip2074f0.checked proof.boundary proof.clear
      (pc.symm ▸ Clock.ip2074f0.bytes) trivial
    obtain ⟨c,bus,ret⟩ := issued.retire proof.boundary
    have actual : traceWith e sig b (m+1) = c := (PlatformStepResult.next.inj (stamp.issued.symm.trans bus)).1
    have after := congrArg View.pc ret.result
    change _ = (raiseSignal (sig m) (traceWith e sig b m)).cpu.RIP + 2 at after
    rw [pc] at after
    rw [actual]
    exact after

end Kernel.Proofs.Direct.NetRun.Calibration
