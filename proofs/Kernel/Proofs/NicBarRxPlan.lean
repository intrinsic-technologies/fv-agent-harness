import Kernel.Proofs.NicBarRxStage
import Kernel.Proofs.RunServiceFirst
import Kernel.Proofs.NicBarRxLoop
import Kernel.Proofs.FlowCertGuardFollow
import Kernel.Proofs.NicBarPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
  {b x y : PlatformState} {o : StepObs}

namespace Rx

def Outside (w : InitialWorld) (p : Addr) :=
  Resume.StableByte w p ∧ ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p ∧ ¬ Window 0x62a9ea 2 p

structure Prepared (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : Ready w e y
  prep : RunService.Preparing e sig b j y
  pc : y.cpu.RIP = 0x2091b5
  word : y.cpu.GPR[0] = 32
  count : tail y.cpu.external 32
  keep : KeepsRegs scratch x.cpu.GPR y.cpu.GPR
  entries : RxEntries y.cpu.external 32
  frame : Frame (Outside w) x.cpu.external y.cpu.external
  path : Span e sig (FlowCert.Guarded w e sig) i x j y

omit [Kernel.Proofs.NetworkConfig] in
theorem tailAway (w : InitialWorld) (hw : valid w) :
    Inside (fun p => Resume.StableByte w p ∧ ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) 0x62a9ea#64 2 := by
  apply tailInput.mono
  intro p hp
  exact ⟨Inputs.stable hw hp,regionOutside hw p (.inl (.inr (.inr hp)))⟩

end Rx

def RxChecked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i x y o => FlowCert.Guarded w e sig i x y o ∨ Checked w e sig i x y o

structure Posted (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : Ready w e y
  pc : y.cpu.RIP = 0x2091bc
  keep : KeepsRegs Rx.scratch x.cpu.GPR y.cpu.GPR
  frame : Frame (Rx.Outside w) x.cpu.external y.cpu.external
  count : Rx.tail y.cpu.external 32
  running : ∃ live, RunService.Running e sig b j 0 live y
  doorbell : ∃ k z, Rx.Prepared w e sig b i x k z ∧ Span e sig (Checked w e sig) k z j y ∧
    Result w e sig 0x2091bc Reg.rxSqDb (.reg 0) k z j y

end Kernel.Proofs.Direct.NicBar
