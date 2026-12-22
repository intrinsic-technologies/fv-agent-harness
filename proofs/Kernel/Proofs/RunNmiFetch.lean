import Kernel.Proofs.RunNmiMasked
import Kernel.Proofs.SlotModelSelected
import Kernel.Proofs.RegistryReturnPlan
import Kernel.Proofs.RunNmiDispatchAfter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {a b c start : PlatformState} {j k : Nat} {i : Fin 16} {v : Fin 256}
variable {x : View} {f ip sp : Addr} {o : StepObs} {s : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
private theorem armNext (s : BusCpu) (branch : Bool) :
    (do if (← RFLAGS.TF) == 1 and ((← IA32_DEBUGCTL.BTF) == 0 or branch) then
          modify ({· with Debug_Single_Step_Trap_Detected := true}) : Walk.Action Unit).run s =
      (.ok (),UserFault.debugSuccess s branch) := by
  spec_bind_with (show RFLAGS.TF.run s = (.ok (s.RFLAGS.extractLsb' 8 1),s) from rfl)
  spec_bind_with (show IA32_DEBUGCTL.BTF.run s = (.ok (s.IA32_DEBUGCTL.extractLsb' 1 1),s) from rfl)
  unfold UserFault.debugSuccess
  split <;> rfl

omit [Kernel.Proofs.NetworkConfig] in
private theorem sameBranch {p : Prop} [Decidable p] {x y : Walk.Action Unit}
    {z : Except (Runtime.Error X86.Exception) Unit × BusCpu}
    (yes : x.run s = z) (no : y.run s = z) : (if p then x else y).run s = z := by
  split <;> assumption

omit [Kernel.Proofs.NetworkConfig] in
private theorem noTrap [Bindings] (flat : FlatCode64 s.CS) (lma : s.IA32_EFER.LMA = 1)
    (dr : s.DR7 = 0x400) (clear : UserFault.debugPending s = false) (branch : Bool) :
    (Check_Debug_Traps branch).run s = (.ok (),UserFault.debugSuccess s branch) := by
  have read : (get : Walk.Action BusCpu).run s = (.ok s,s) := rfl
  have rf : RFLAGS.RF.run s = (.ok (s.RFLAGS.extractLsb' 16 1),s) := rfl
  unfold Check_Debug_Traps
  rw [accelerated_eq_self]
  unfold Check_Debug_Traps.source
  iterate 5 spec_bind_with read
  cases enabled : UserFault.debugEnabled s
  · unfold UserFault.debugEnabled at enabled
    simp only [enabled,Bool.false_eq_true,↓reduceIte]
    exact armNext s branch
  · unfold UserFault.debugEnabled at enabled
    simp only [enabled,↓reduceIte]
    spec_bind_with read
    spec_bind_with rf
    apply sameBranch
    case' yes => spec_bind_with (getInstructionBreakpointMatch_run s flat lma ⟨dr⟩)
    case' no =>
      spec_bind_with (show (Std.Bits.Zero 4 : Walk.Action (BitVec 4)).run s = (.ok 0,s) from rfl)
      spec_bind_rfl!
    all_goals
      iterate 4 spec_bind_with read
      unfold UserFault.debugPending at clear
      simp only [clear,Bool.false_eq_true,↓reduceIte]
      exact armNext s branch

omit [Kernel.Proofs.NetworkConfig] in
theorem canFetch (src : UserRun.Source i a) (clear : ¬ UserRun.TakeNmi (input e a))
    (single : a.cpu.Debug_Single_Step_Trap_Detected = false) : UserRun.CanFetch e a := by
  letI : Bindings := bindAt e a
  have clean : UserFault.debugPending (input e a) = false := by
    change (a.cpu.Debug_Single_Step_Trap_Detected or a.cpu.Debug_Task_Switch_Trap_Detected or
      a.cpu.Debug_Breakpoint_Trap_Detected or a.cpu.Debug_Bus_Lock_Trap_Detected) = false
    rw [single,src.task,src.breakpt,src.busLock]
    rfl
  have lma : a.cpu.IA32_EFER.LMA = 1 := by
    rw [src.slot.system.efer]
  intro bus es
  let t := {input e a with external := bus,traceEventsRev := es}
  exact ⟨(src.dispatch e).replay clear bus es,
    noTrap (s := resetStepFields t) src.slot.user.flat lma src.slot.system.dr7 clean t.Branch_Taken⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem initialTF (old : Addr) :
    (iretFlags old (SysTransition.sanitize 2)).extractLsb' 8 1 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have : j = 0 := by omega
  subst j
  rw [BitVec.getLsbD_extractLsb',Nat.add_zero]
  simp only [iretFlags,RFLAGS_Type.setTF,RFLAGS_Type.setDF,RFLAGS_Type.setOF,
    RFLAGS_Type.setNT,RFLAGS_Type.setRF,RFLAGS_Type.setAC,RFLAGS_Type.setID,
    RFLAGS_Type.setIF,RFLAGS_Type.setIOPL,RFLAGS_Type.setVIF,RFLAGS_Type.setVIP,
    getLsbD_setSlice _ _ _ _ 8 (by decide : 8 < 64)]
  rfl

theorem firstDebug {online : Bool}
    (out : Registry.Returned w e sig start online ip sp (SysTransition.sanitize 2) k c) :
    c.cpu.Debug_Single_Step_Trap_Detected = false ∧ c.cpu.RFLAGS.extractLsb' 8 1 = 0 := by
  obtain ⟨l,t,_,_,act,rfl⟩ := out.issue
  exact ⟨act.ready.run.singleStep,initialTF (raiseSignal (sig l) t).cpu.RFLAGS⟩

theorem UserRoundTrip.tf {d : PlatformState} {r : StepObs}
    (p : UserRoundTrip i w e sig k b d c o r) :
    c.cpu.RFLAGS.extractLsb' 8 1 = b.cpu.RFLAGS.extractLsb' 8 1 := by
  rw [p.flags,← PrepNmi.clean_bit _ 8 (by decide),PrepNmi.clean_saved,
    PrepNmi.clean_bit _ 8 (by decide)]

theorem UserRoundTrip.single {d : PlatformState} {r : StepObs}
    (p : UserRoundTrip i w e sig k b d c o r) :
    c.cpu.Debug_Single_Step_Trap_Detected = false := by
  letI : Bindings := bindAt e (raiseSignal (sig (k+1)) d)
  rw [p.leave.cpu]
  exact p.returning.armed.ready.singleStep

theorem UserPauses.gpr (p : UserPauses i w e sig k b j c) : c.cpu.GPR = b.cpu.GPR := by
  induction p with
  | nil => rfl
  | cons trip _ ih => exact ih.trans trip.trip.restore.resumes.2.2.1

theorem UserPauses.tf (p : UserPauses i w e sig k b j c) :
    c.cpu.RFLAGS.extractLsb' 8 1 = b.cpu.RFLAGS.extractLsb' 8 1 := by
  induction p with
  | nil => rfl
  | cons trip _ ih => exact ih.trans trip.tf

theorem UserPauses.single (p : UserPauses i w e sig k b j c)
    (startClear : b.cpu.Debug_Single_Step_Trap_Detected = false) :
    c.cpu.Debug_Single_Step_Trap_Detected = false := by
  induction p with
  | nil => exact startClear
  | cons trip _ ih => exact ih trip.single

theorem Resumed.canFetch (h : Resumed i w e sig start j c)
    (single : c.cpu.Debug_Single_Step_Trap_Detected = false) :
    UserRun.CanFetch e (raiseSignal (sig j) c) := by
  apply RunNmi.canFetch (h.user.ready.toSource.raise _) h.clear
  rcases sig j with _ | (_ | _) <;> exact single

end Kernel.Proofs.Direct.RunNmi
