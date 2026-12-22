import Kernel.Proofs.BlockedOriginHistory
import Kernel.Proofs.ProcessSwitchVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessSwitch ProcessPipeCall
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192

inductive Bound (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (d : Nat) : Prop
  | user : CoveredPrefix e sig b d → (traceWith e sig b d).cpu.CPL = 3 → Bound e sig b d
  | change {k p wr xs} : FirstUser (Execution.traceWith e sig b) k →
      Execution.CoveredPrefix e sig b (d+1) → Commit (Execution.traceWith e sig b) k d p wr xs →
      (traceWith e sig b d).cpu.CPL ≠ 3 → Bound e sig b d

def AtSource (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (i : Slot)
    (j d : Nat) : Prop :=
  let s := Execution.traceWith e sig b
  (s d).cpu.CPL ≠ 3 ∧ ∀ k p wr xs, FirstUser s k → Commit s k d p wr xs →
    Issuer pin s k d p wr xs i j ∧
      (nr s j = scalar wr →
        (∀ r, j < r → r < d → ∀ ys, ¬ Commit s k r p wr ys) ∧
        ∀ l, d < l → Execution.CoveredPrefix e sig b l → Next s i j l →
          PipeResult (who s k) pin s k i j l p wr)

def FreshBound (accepts : Nat → Prop) : Prop :=
  ∀ {w e sig b j v n ip d},
    PhysicalEntry LiveQueueVisits w e sig b j v → IssuedCall w e sig b j v n ip →
    accepts (nr (traceWith e sig b) j) → j < d →
    BlockFrame.Interior (traceWith e sig b) j d → Bound e sig b d →
    AtSource e sig b v j d ∨
    ∃ l y, j < l ∧ l ≤ d ∧ Approach w e sig b l y ∧ NewOrCarried w e sig b v j l y

def OtherBound : Prop :=
  ∀ {w e sig b j v d}, KernelVisit w e sig b j v →
    (4 ≤ nr (traceWith e sig b) j ∨ UserRun.AtTrap w sig (j+1) v (traceWith e sig b (j+1))) →
    j < d → BlockFrame.Interior (traceWith e sig b) j d → Bound e sig b d →
    ∃ l y, j < l ∧ l ≤ d ∧ Approach w e sig b l y ∧
      ∀ i, BlockedIO y i → Carried w e sig b i j (traceWith e sig b j) l y

def PeerCarries : Prop :=
  ∀ {w e sig b i v k l y}, BlockedIO y i → i ≠ v →
    User (traceWith e sig b) k v → k ≤ l → BlockFrame.Interior (traceWith e sig b) k l →
    Frame (IssueBytes i) (traceWith e sig b k).cpu.external y.cpu.external →
    Frame (UserState.Reads i) (traceWith e sig b k).cpu.external y.cpu.external →
    (∀ {a p wr r ys}, FirstUser (Execution.traceWith e sig b) a →
      k ≤ r → r < l → Commit (Execution.traceWith e sig b) a r p wr ys → owner p wr = v) →
    Carried w e sig b i k (traceWith e sig b k) l y

def ScanCarries : Prop :=
  ∀ {w e sig b k l x y u}, Sleepers w e sig b k x → Booted pin w e b →
    traceWith e sig b k = x → CoveredPrefix e sig b k →
    Span e sig (ParkScanTick w e sig u) k x l y →
    Frame ParkOutside x.cpu.external y.cpu.external → Sleepers w e sig b l y

end Kernel.Proofs.Direct.PipeRetry
