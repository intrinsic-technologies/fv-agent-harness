import Kernel.Proofs.ColdPhase
import Kernel.Proofs.NicExecResponse

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
  {b a c x y : PlatformState} {i j k n : Nat} {J : Strengthening} {I : Invariant}
  {t u : BusCpu} {o : StepObs} {Q : Resume.Post}

structure InitSpan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (a : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  start : ColdPhase.At w e sig b i a
  pc : a.cpu.RIP = 0x20802d
  path : Span e sig (NicExec.InitCheck w e sig) i a j c

namespace InitSpan

theorem ofParts (h : ColdPhase.At w e sig b i a) (pc : a.cpu.RIP = 0x20802d)
    (first : Span e sig (NicExec.Guarded w e sig) i a k x)
    (bars : Span e sig (NicBar.Checked w e sig) k x j c) : InitSpan w e sig b i a j c :=
  ⟨h,pc,(first.map fun _ _ _ _ _ chk => .inl chk).trans
    (bars.map fun _ _ _ _ _ chk => .inr chk)⟩

end InitSpan

end Kernel.Proofs.Direct.RunIngress
