import Kernel.Proofs.UserFaultOwner
import Kernel.Proofs.UserRunFinish

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable
open SlotModel.FaultDispatch (Owner)
open ProcessRun (Roles)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k h : Nat} {b c : PlatformState} {i : Fin 16}

def pidMove (s : BusCpu) : BusCpu :=
  finishDecoded false (writeResult (afterFetches s 6) (.reg 0) 31#32 (BitVec.add s.RIP 5#64))

theorem pidMove.ax (s : BusCpu) : regRax (pidMove s) = 31 := by
  have read := Operand.read_writeResult_self32 (afterFetches s 6) 0 31#32 (BitVec.add s.RIP 5#64)
  rw [Operand.read_reg64] at read
  exact read

theorem pidMove.finish (s : BusCpu) (msr : s.«MSRLIST::In_Process» = false) :
    let t := normalExit s (pidMove (fetchInput s))
    t.RIP = s.RIP + 5 ∧ regRax t = 31 ∧
      t.Debug_Single_Step_Trap_Detected = (fetchInput s).Debug_Single_Step_Trap_Detected ∧
      t.RFLAGS.extractLsb' 8 1 = s.RFLAGS.extractLsb' 8 1 := by
  have pc : (if !false && !false && !s.«MSRLIST::In_Process» then
      s.RIP + 5 else s.RIP) = s.RIP + 5 := by rw [msr]; rfl
  unfold normalExit
  split <;> exact ⟨pc,pidMove.ax (fetchInput s),rfl,fetchInput_bit s 8 (by decide)⟩

theorem pidMove.single (s : BusCpu) (single : s.Debug_Single_Step_Trap_Detected = false)
    (tf : s.RFLAGS.extractLsb' 8 1 = 0) :
    (fetchInput s).Debug_Single_Step_Trap_Detected = false := by
  change (UserFault.debugSuccess (resetStepFields s) s.Branch_Taken).Debug_Single_Step_Trap_Detected = false
  have flag : (resetStepFields s).RFLAGS.extractLsb' 8 1 = 0 := tf
  unfold UserFault.debugSuccess
  dsimp only
  rw [flag]
  exact single

end Kernel.Proofs.Direct.UserRun
