import Kernel.Proofs.ProcessSwitchWaitPlan
import Kernel.Proofs.ProcessSwitchBoundary

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (AtDispatchEntry Fresh procWord WaitParkTickS)
open SlotModel.Schedule (roundSlot Rechecked)
open ProcessRun (field field_load lm)
open RunGuardCold (ParkHandler ParkPrefix ParkReturn ParkFacts ParkAdvanceTick)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 560000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c x : PlatformState} {i v : Fin 16} {k j l t n first q : Nat} {ret ip pid : Addr}
  {u : Option (Fin 16)} {idle flag : Bool} {d z : View}

theorem LiveTarget.ofFields (pos : 0 < pid.toNat) (small : pid.toNat < 2^31)
    (live : Transport.live lm a v) (par : field a v 696 = field a i lm.procPidOff)
    (eq : (field a v lm.procPidOff).toNat = pid.toNat)
    (unique : ∀ r, field a r lm.procStateOff = 3 → field a r 696 = field a i lm.procPidOff →
      field a r lm.procPidOff = field a v lm.procPidOff → r = v) :
    LiveTarget a.cpu.external i v pid := by
  have low : (pid.setWidth 32).toNat = pid.toNat := by
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
  have nz : pid.setWidth 32 ≠ 0 := by
    intro zero
    rw [zero] at low
    simp at low
    omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold FamilyWait4.anyPid
    rw [BitVec.msb_eq_decide,low,decide_eq_false (by omega)]
    simp
    exact nz
  · rcases live with run | wait
    · exact .inl ((field_load a v (off := 688) (by decide)).trans
        (congrArg UInt32.toBitVec run))
    exact .inr ((field_load a v (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec wait))
  · exact (field_load a v (off := 696) (by decide)).trans ((congrArg UInt32.toBitVec par).trans
      (field_load a i (off := 692) (by decide)).symm)
  · exact (field_load a v (off := 692) (by decide)).trans (BitVec.eq_of_toNat_eq (eq.trans low.symm))
  intro r dead parent same
  exact unique r (UInt32.toBitVec_inj.mp ((field_load a r (off := 688) (by decide)).symm.trans dead))
    (UInt32.toBitVec_inj.mp ((field_load a r (off := 696) (by decide)).symm.trans
      (parent.trans (field_load a i (off := 692) (by decide)))))
    (UInt32.toBitVec_inj.mp ((field_load a r (off := 692) (by decide)).symm.trans
      (same.trans (field_load a v (off := 692) (by decide)))))

variable [Kernel.Proofs.NetworkConfig]

theorem waitArguments (entry : AtDispatchEntry w e sig b j i ip k c)
    (fresh : Fresh i (view c) d) (hd : SlotModel.SysTransition.Handler d 24 0x200cae z) (mt : Matches z (view a)) :
    (view a).regs[6] = (traceWith e sig b j).cpu.GPR[7] ∧
    (view a).regs[1] = (traceWith e sig b j).cpu.GPR[2] := by
  obtain ⟨_,target,_,options,_⟩ := fresh.user _ entry.origin.regs
  obtain ⟨_,target',_,options',_⟩ := hd.args 0
  rw [mt.regs]
  exact ⟨target'.trans target,options'.trans options⟩

end Kernel.Proofs.Direct.ProcessSwitch
