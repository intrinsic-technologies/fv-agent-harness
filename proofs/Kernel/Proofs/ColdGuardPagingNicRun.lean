import Kernel.Proofs.RegistryBoundary
import Kernel.Proofs.RegistryUser
import Kernel.Proofs.NicAdminResetRun
import Kernel.Proofs.ColdGuardPagingNicProbe
import Kernel.Proofs.ColdGuardPagingNicState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b c : PlatformState} {i j k l : Nat}

theorem NicAdmin.ResetReturn.registryFrame (out : NicAdmin.ResetReturn w e sig i b j c) :
    Frame (Registry.nicFixed w) b.cpu.external c.cpu.external := by
  refine out.frame.mono fun p hp => ⟨NicAdmin.Probe.Kept.ofRegistry hp,?_⟩
  have stack := hp.2.2.1
  unfold Window at stack ⊢
  omega

namespace BootPair

def ResetStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i b c o => NicAdmin.ReadCheck w e sig i b c o ∨ NicExec.AdminCheck w e sig i b c o

structure ResetBranch (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (l : Nat) (a : PlatformState) (i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop where
  frame : Frame (Registry.nicFixed w) b.cpu.external c.cpu.external
  state : ∃ k, 62 ≤ k ∧ k+10+Paging.cost ≤ l ∧ ResetState w e sig model k a.cpu.GPR j c
  exit : (∃ u d, Span e sig (NicAdmin.ReadCheck w e sig) i b u d ∧
      NicAdmin.ResetReturn w e sig i b u d ∧ d.cpu.RIP = 0x208dcb ∧ DmaCold.Ready d ∧
      Span e sig (NicExec.AdminCheck w e sig) u d j c ∧ u+66101 ≤ j ∧
      NicExec.AdminStart w e sig u d j c) ∨
    (Span e sig (NicAdmin.ReadCheck w e sig) i b j c ∧
      NicAdmin.ResetReturn w e sig i b j c ∧ c.cpu.RIP = 0x208ed0)

end BootPair

end Kernel.Proofs.Direct
