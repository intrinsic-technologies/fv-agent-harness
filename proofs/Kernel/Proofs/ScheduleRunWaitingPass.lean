import Kernel.Proofs.ScheduleRunWaitingFrame
import Kernel.Proofs.ScheduleRunWaitingPrefix

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick PeerImage PeerReply ParkedRetry RetryNumber)
open SlotModel (KernelChecked)
open SlotModel.Schedule (stateWord IdleFrame IdleOutside IdlePoll IdleChosen ScanReturn
  ScanWords scanTop scanBP RetryAt roundSlot scanFirst roundCost)
open SlotModel.FaultDispatch (IdleControl idle_scan)
open Schedule (Logged)
open ProcessRun (field field_load lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k l first cost : Nat} {u : Option (Fin 16)} {ret : Addr}
  {v : Fin 16}

structure WaitingAdvance (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (u : Option (Fin 16)) (ret : Addr) (cost k : Nat)
    (x : PlatformState) (l : Nat) (y : PlatformState) : Prop where
  checked : Span e sig (CheckedTick w e sig b) k x l y
  elapsed : k + cost ≤ l
  state : WaitingScan w e sig b l y u ret
  frame : Frame IdleOutside x.cpu.external y.cpu.external
  history : (Span e sig (Logged e sig (KernelChecked w e sig)) k x l y ∧ IdleFrame w e sig l x y) ∨
    (Span e sig (IdleControl w e sig) k x l y ∧ SlotModel.FaultDispatch.Context w e y ∧
      SlotModel.Kept x y ∧ SlotModel.DataKept x y ∧ SlotModel.Trap.Caches x y)

theorem WaitingScan.blockedFacts (h : WaitingScan w e sig b k x u ret)
    (wait : stateWord x.cpu.external v = 2) :
    PeerImage x.cpu.external v ∧ PeerReply x.cpu.external v ∧
    ∃ old, ParkedRetry v old x.cpu.external := by
  have live : field x v lm.procStateOff = 2 :=
    UInt32.toBitVec_inj.mp ((field_load x v (off := 688) (by decide)).symm.trans wait)
  obtain ⟨img,status⟩ := h.peers v (.inr live)
  cases status with
  | fresh run _ _ _ | saved run _ => exact absurd (run.symm.trans wait) (by decide)
  | blocked _ reply words => exact ⟨img,reply,_,words⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem retryNumberBound {nr : Addr} (eligible : RetryNumber nr) : nr.toNat < 34 := by
  simp [RetryNumber] at eligible
  rcases eligible with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Kernel.Proofs.Direct.RunGuardCold
