import Kernel.Proofs.SysTransitionRetryWriteTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunSecurity (BusAgree replaceRam)
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (WithControl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n : Nat} {b c : PlatformState} {o : StepObs} {D : Addr → Prop}
  {J : Addr → UInt8 → Prop} {R : Resume.Post}

def PrivateReplay (e : PlatformEnv) (a : PlatformState) (t : BusCpu) : Prop :=
  ∀ m : Ram, AgreeOutside Kernel.Spec.PageTable.privatePage.contains m a.cpu.external →
    ∃ u, BusStep e (replaceRam a m) u ∧ BusAgree Kernel.Spec.PageTable.privatePage.contains t u

def ReadsAt (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (a : PlatformState) : Prop :=
  ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 (raiseSignal (sig k) a).cpu.CR3 = some v → v ≠ 0 →
    ∀ t, BusStep e (raiseSignal (sig k) a) t → PrivateReplay e (raiseSignal (sig k) a) t

theorem guard_at (h : HighCert.KernelSecure D J w e sig k b c o)
    (reads : ReadsAt e sig k b) : KeyHandoff.GuardCheck e sig k b c o := by
  cases h.kernel with
  | issue wit =>
    obtain ⟨t,issued,served⟩ := wit.bus
    have pre := wit.ready.toReady.raise (sig k)
    refine ⟨KeyHandoff.Guarded.ofStep served.exactStep ?_,secure_stage h⟩
    intro v act ne m _ same
    obtain ⟨_,alt,rel⟩ := reads v act ne t issued.uniform.1 m same
    exact KeyHandoff.paired pre.world pre.dma pre.bar issued.uniform.1 same alt rel
  | pause p => exact KeyHandoff.kernel_checked (.inl p.slot)

end Kernel.Proofs.Direct.SlotModel.SysTransition
