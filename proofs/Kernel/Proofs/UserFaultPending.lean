import Kernel.Proofs.UserFaultPttt

namespace Kernel.Proofs.Direct.UserFault
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option pp.structureInstances false
set_option pp.maxSteps 280

variable {s : BusCpu}

private theorem both {test : Prop} [Decidable test] {l r : Walk.Action Unit}
    {out : Except (Runtime.Error X86.Exception) Unit × BusCpu}
    (yes : l.run s = out) (no : r.run s = out) :
    (if test then l else r).run s = out := by
  split <;> assumption

theorem pending [inst : Bindings] (env : Walk.PlatformControls inst)
    (flat : FlatCode64 s.CS) (lma : s.IA32_EFER.LMA = 1) (dr : s.DR7 = 0x400)
    (aet : s.AET_EVENT_CTRL.ENABLE = 0) (mov : s.Event_Blocked.MOVSS_BLOCKING = false)
    (single : s.Debug_Single_Step_Trap_Detected = true)
    (task : s.Debug_Task_Switch_Trap_Detected = false)
    (bus : s.Debug_Bus_Lock_Trap_Detected = false) (branch : Bool) :
    (Check_Debug_Traps branch).run s =
      (.error (.raised (.Exception_Info debugInfo)),debugFault s) := by
  let t := {s with
    Debug_Single_Step_Trap_Detected := true,
    Debug_Task_Switch_Trap_Detected := false, Debug_Bus_Lock_Trap_Detected := false}
  have eq : t = s := by
    have values (single' task' bus' : Bool) (hs : single' = s.Debug_Single_Step_Trap_Detected)
        (ht : task' = s.Debug_Task_Switch_Trap_Detected) (hb : bus' = s.Debug_Bus_Lock_Trap_Detected) :
        {s with
          Debug_Single_Step_Trap_Detected := single',
          Debug_Task_Switch_Trap_Detected := task', Debug_Bus_Lock_Trap_Detected := bus'} = s := by
      rw [hs,ht,hb]
    exact values _ _ _ single.symm task.symm bus.symm
  have enabled : debugEnabled t = true := by
    change debugEnabled s = true
    unfold debugEnabled
    rw [mov,aet]
    rfl
  have detected : debugPending t = true := rfl
  have hg : (get : Walk.Action BusCpu).run t = (.ok t,t) := rfl
  have hr : RFLAGS.RF.run t = (.ok (t.RFLAGS.extractLsb' 16 1),t) := rfl
  have hf := pttt_disabled env (debugCleared t)
  rw [← eq]
  unfold Check_Debug_Traps
  rw [accelerated_eq_self]
  unfold Check_Debug_Traps.source
  iterate 5 spec_bind_with hg
  unfold debugEnabled at enabled
  simp only [enabled,↓reduceIte]
  spec_bind_with hg
  spec_bind_with hr
  apply both
  case' yes => spec_bind_with (getInstructionBreakpointMatch_run t flat lma ⟨dr⟩)
  case' no =>
    spec_bind_with (show (Std.Bits.Zero 4 : Walk.Action (BitVec 4)).run t = (.ok 0,t) from rfl)
    spec_bind_rfl!
  all_goals
    iterate 4 spec_bind_with hg
    unfold debugPending at detected
    simp only [detected,↓reduceIte]
    spec_bind_with hg
    iterate 5 spec_bind_rfl
    spec_bind_rfl!
    spec_bind_rfl
    spec_bind_with hf
    rfl

end Kernel.Proofs.Direct.UserFault
