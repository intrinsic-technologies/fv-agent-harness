import Kernel.Proofs.ProcessRunExecService
import Kernel.Proofs.RunServiceFresh
import Kernel.Proofs.FsRunVisitUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum OutsideCall AnswerWords)
open Kernel.Proofs.Direct.SlotModel.Schedule (Parked modeAddr mode_nat mode_inside successor
  successor_ne HeldBytes Visit VisitStep LoggedVisit)
open Direct.Schedule (OutsideTF procTF_nat Logged)
open Direct.RunService (Registration)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k l n : Nat}
  {b c d : PlatformState} {i : Fin 16} {ip entry sp : Addr}

namespace ExecVisit
variable (v : ExecVisit w e sig b j n i ip k c)
include v

theorem owner : Schedule.owner c.cpu.external = Schedule.owner (traceWith e sig b j).cpu.external := by
  apply v.frame.load (n := 32)
  refine ⟨fpuOwner.1,fpuOwner.2.1,?_⟩
  intro p lo hi
  refine ⟨?_,(fpuOwner.2.2 p lo hi).input⟩
  unfold outsideExec OutsideCall OutsideTF Window
  rw [procTF_nat]
  simp only [BitVec.reduceToNat] at lo hi
  omega

theorem currentWord : Schedule.current c.cpu.external = (slotNum i).setWidth 32 := by
  rw [Schedule.current,SysTransition.current_load,v.current]
  exact (by decide +kernel : ∀ u : Fin 16,
    u.val.toUInt32.toBitVec = (slotNum u).setWidth 32) i

end ExecVisit

end Kernel.Proofs.Direct.SlotModel.ProcessRun
