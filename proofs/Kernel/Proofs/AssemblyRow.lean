import Kernel.Proofs.AssemblyFamilyPlan
import Kernel.Proofs.AssemblySliceRefusedQuiet
import Kernel.Proofs.RunGuardRecurring
import Kernel.Proofs.ProcessRunExecResources
import Kernel.Proofs.ProcessRunExitTicks

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall)
open BootPair (VisitAt)
open RunGuardCold (AnswerReady refusedQuiet refusedReady execDeniedPick costedAfter)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev RowTest := Nat → Fin 16 → TraceStates → Nat → Prop
abbrev RowPost := InitialWorld → PlatformEnv → SignalSchedule → PlatformState → Nat → Fin 16 → Resume.Post

def RowWith (run : InitialWorld → PlatformEnv → SignalSchedule → PlatformState →
    Resume.Post → Nat → PlatformState → Prop) (accepts : RowTest) (stop : RowPost) : Prop :=
  ∀ {w e sig b k i n ip}, Here w e sig b (k+1) (traceWith e sig b (k+1)) →
    LaterUser w e sig b k (traceWith e sig b k) i →
    UserRun.UserEdge w e sig b i k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k) →
    IssuedCall w e sig b k i n ip → ¬ FreshGetpid i (traceWith e sig b k) →
    accepts (regRax (traceWith e sig b k).cpu).toNat i (traceWith e sig b) k →
    run w e sig b (stop w e sig b k i) (k+1) (traceWith e sig b (k+1))

def AnswerStop : RowPost := fun w e sig b _ i l y =>
  ∃ r, AnswerReady w e sig b (UserResources w) i r l y

def ExitGroupStop : RowPost := fun w e sig b k i l y =>
  Here w e sig b (k+1) (traceWith e sig b (k+1)) ∧
  LaterUser w e sig b k (traceWith e sig b k) i ∧
  UserRun.UserEdge w e sig b i k (traceWith e sig b k)
    (traceWith e sig b (k+1)) (obsWith e sig b k) ∧
  ∃ n ip, SlotModel.ProcessExit.AtExit w e sig b k n i ip l y

end Kernel.Proofs.Direct.Assembly.Slice
