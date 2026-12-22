import Kernel.Proofs.NicAdminMacWritePost
import Kernel.Proofs.SysTransitionTrapOrigin
import Kernel.Proofs.PrepQuietReadPipeRun

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {x y : View} {i p : Fin 16} {sp ret : Addr}
  {a c : PlatformState} {D : Addr → Prop}

def Bounded (len result : Addr) : Prop :=
  result ≠ kBlock → result.toInt ≥ 0 → result.toNat ≤ min len.toNat 4096

private theorem zeroBound (len : Addr) : Bounded len 0 := by
  intro _ _
  exact Nat.zero_le _

private theorem negativeBound {v : Addr} (len : Addr) (neg : v.toInt < 0) : Bounded len v :=
  fun _ nonneg => (Int.not_lt_of_ge nonneg neg).elim

theorem readBounded (out : SysRead.PipeResult i p sp ret x y) : Bounded x.regs[1] y.regs[0] := by
  unfold SysRead.PipeResult at out
  split at out
  · rw [out.back.result]
    exact zeroBound _
  split at out
  · rw [out.back.result,SysRead.emptyResult]
    split
    · exact zeroBound _
    · exact fun ne => (ne rfl).elim
  split at out
  · rw [out.back.result]
    intro _ _
    have small := SysRead.amount_le x p
    rw [bump,addr_nat (by omega)]
    exact Nat.min_le_right _ _
  rw [out.back.result]
  exact negativeBound _ (by decide)

open SlotModel.DwordCompare.Write

theorem lowBounded (out : LowReturn x i sp ret y) : Bounded x.regs[1] y.regs[0] := by
  cases out with
  | stop v val q =>
    rw [q.ax]
    rcases val with rfl | rfl | rfl | rfl
    · exact negativeBound _ (by decide)
    · exact negativeBound _ (by decide)
    · exact zeroBound _
    · exact fun ne => (ne rfl).elim
  | fail _ q =>
    rw [q.out.ax]
    exact negativeBound _ (by decide)
  | pipe _ _ _ _ _ _ q =>
    rw [q.out.ax]
    intro _ _
    rw [size,countNat]
    exact Nat.le_refl _

end Kernel.Proofs.Direct.ProcessPipeCall
