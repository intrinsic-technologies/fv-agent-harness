import Kernel.Proofs.RunMacAdmin
import Kernel.Proofs.ColdPhase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b₀ b c : PlatformState} {I : PlatformState → Prop} {P : Check}
variable {i j k n : Nat} {pc : Addr} {op : Form} {x : View} {Q : View → Prop}

def Guard (e : PlatformEnv) (sig : SignalSchedule) (P : Check) : Check :=
  fun k x y o => P k x y o ∧ NicExec.SafeJournal (storesAt e (raiseSignal (sig k) x))

abbrev Tracked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  Guard e sig (Nmi.Tracked w e sig)

structure At (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (i : Nat) (b : PlatformState) : Prop where
  reached : Reached w e sig b₀ i b
  context : Nmi.ContextAt e b
  path : Span e sig (Tracked w e sig) 0 b₀ i b

theorem beginAt (hb : Booted pin w e b) : At w e sig b 0 b :=
  ⟨⟨Boundary.boot hb,rfl,covered_zero⟩,Nmi.Context.boot hb,.zero _ _⟩

theorem At.base (h : At w e sig b i c) : ColdPhase.At w e sig b i c :=
  ⟨h.reached,h.context,h.path.map fun _ _ _ _ _ check => check.1⟩

theorem At.mac (h : At w e sig b i c) (hb : Booted pin w e b) : RunMac.Cursor w e sig b i c := by
  refine ⟨RunMac.coldPrefix hb h.base.actual ?_,h.reached.covered,h.reached.actual⟩
  intro k lt
  exact RunMac.Skip.ofWindows ((h.path.traced (b₀ := b) rfl covered_zero).2.2 k
    (Nat.zero_le _) lt).2

end Kernel.Proofs.Direct.RunGuardCold
