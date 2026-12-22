import Kernel.Proofs.SysTransitionRetryWriteTick
import Kernel.Proofs.DwordCompareWriteCombine
import Kernel.Proofs.RunGuardCost
import Kernel.Proofs.SysTransitionRetryReturn
import Kernel.Proofs.DwordCompareWriteChange
import Kernel.Proofs.DwordCompareWritePhysical
import Kernel.Proofs.ScheduleRunVisitRecord

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (Logged StartDetail)
open Kernel.Proofs.Direct.SlotModel.Schedule (scanTop retrySp RetryFrame carry_prior)
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (WithControl)
open Kernel.Proofs.Direct.ProcessRun (field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {a pre : PlatformState} {idle : Bool} {first n : Nat} {ret sp : Addr} {u : Option (Fin 16)}
  {i : Fin 16} {x : View} {m r : Ram} {P : Addr → Prop}

theorem rootAddr.bounds (u : Option (Fin 16)) :
    0x20d000 ≤ (rootAddr u).toNat ∧ (rootAddr u).toNat + 8 ≤ 0x211d60 := by
  cases u with
  | none => unfold rootAddr; decide
  | some j =>
    unfold rootAddr
    rw [field_nat j (by decide)]
    have := j.isLt
    omega

theorem RestoreRoot.carry (h : RestoreRoot m u) (fr : Frame P m r)
    (cur : Inside P 0x20d1f0 4) (word : Inside P (rootAddr u) 8)
    (tables : Kernel.Proofs.Direct.Schedule.Installed r u) : RestoreRoot r u :=
  ⟨(fr.load (n := 32) cur).trans h.cur,(fr.load (n := 64) word).trans h.word,tables⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
