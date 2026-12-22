import Kernel.Proofs.BootContinuationSpan
import Kernel.Proofs.ConsoleSafetyLog

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.GrubBoot (Suffix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {s : GrubBoot.State} {source e : PlatformEnv}
  {start model b x y : PlatformState} {sig : SignalSchedule} {i j k : Nat}
  {original : Ram} {r caller : Regs} {P : Check} {Z : Resume.Post}

theorem Through.writes (pre : Through w s source e start model sig k) :
    Console.Writes (obsWith source sig start) k = Console.Writes (obsWith e sig model) k := by
  suffices ∀ j ≤ k, Console.Writes (obsWith source sig start) j =
      Console.Writes (obsWith e sig model) j from this k (Nat.le_refl _)
  intro j
  induction j with
  | zero =>
    intro _
    exact (Console.Writes.zero (obs := obsWith source sig start)).trans
      (Console.Writes.zero (obs := obsWith e sig model)).symm
  | succ j ih =>
    intro le
    rw [Console.Writes.succ,Console.Writes.succ,ih (Nat.le_of_succ_le le),
      (pre.effects j le).1]

end Kernel.Proofs.Direct.BootPair
