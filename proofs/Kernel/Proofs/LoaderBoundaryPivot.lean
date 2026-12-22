import Kernel.Proofs.SysTransitionLanding
import Kernel.Proofs.LoaderBoundaryJournal

namespace Kernel.Proofs.Direct.SlotModel.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
open Direct.LoaderBoundary (LogCert)
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b : PlatformState} {x : View}

theorem savedRsp : Inside Workspace 0x62a980 8 :=
  ⟨by decide,by decide,fun _ lo hi =>
    .inl ⟨Nat.le_trans (by decide) lo,Nat.lt_of_lt_of_le hi (by decide)⟩⟩

theorem savedRspLog (v : Addr) : NicExec.SafeJournal (Write.store 0x62a980 v).journal :=
  .store (by decide) (by decide)

theorem logFirstPush (y : View) (ip : y.pc = 0x20707e) (sp : y.sp = 0x1240000) :
    LogCert Site 1 y (fun z => z = ⟨0x207080,y.put 4 0x123fff8,y.flags,
      memStore y.ram 0x123fff8 0x23#64⟩) := by
  have addr : y.sp-8 = 0x123fff8 := by rw [sp]; decide
  refine .issue ip20707e ip ?_ ?_ fun _ => .done ?_
  · change Inside Workspace (y.sp-8) 8
    rw [addr]
    exact firstPush
  · intro _
    change NicExec.SafeJournal (Write.store (y.sp-8) 0x23#64).journal
    rw [addr]
    exact .store (by decide) (by decide)
  · change View.mk (y.pc+2) (y.put 4 (y.sp-8)) y.flags (memStore y.ram (y.sp-8) 0x23#64) = _
    rw [ip,addr] <;> rfl

theorem logSaveRsp (pc : x.pc = 0x207070) :
    LogCert Site 1 x (fun y => y = ⟨0x207077,x.regs,x.flags,memStore x.ram 0x62a980 x.regs[4]⟩) := by
  have ea : x.pc+7+(0x423909#32).signExtend 64 = 0x62a980 := by rw [pc]; decide +kernel
  refine .issue ip207070 pc ?_ ?_ fun _ => .done ?_
  · change Inside Workspace (x.pc+7+(0x423909#32).signExtend 64) 8
    rw [ea]
    exact savedRsp
  · intro _
    change NicExec.SafeJournal (Write.store (x.pc+7+(0x423909#32).signExtend 64) x.regs[4]).journal
    rw [ea]
    exact savedRspLog _
  · change View.mk (x.pc+7) x.regs x.flags
      (memStore x.ram (x.pc+7+(0x423909#32).signExtend 64) x.regs[4]) = _
    rw [ea,pc] <;> rfl

theorem logPivot (pc : x.pc = 0x207070) :
    LogCert Site 3 x (fun y => y = pushing x 1 0x207080 0x123fff8) := by
  refine (logSaveRsp pc).bind (k := 2) ?_
  rintro _ rfl
  refine .issue ip207077 rfl trivial (fun _ => .nil) fun _ => ?_
  let y : View := ⟨0x20707e,x.put 4 0x1240000,x.flags,memStore x.ram 0x62a980 x.regs[4]⟩
  change LogCert Site 1 y _
  have sp : y.sp = 0x1240000 := by simp [y,View.sp,View.reg,View.put]
  refine (logFirstPush y rfl sp).bind (k := 0) ?_
  rintro _ rfl
  apply LogCert.done
  simp [y,pushing,View.put,stackWords,Schedule.cell,Schedule.stackTF,trapWord]

end Kernel.Proofs.Direct.SlotModel.LoaderBoundary
