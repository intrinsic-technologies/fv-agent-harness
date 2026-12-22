import Kernel.Proofs.FamilyVmMmapSmallPlan
import Kernel.Proofs.FamilyVmGrowFinish
import Kernel.Proofs.FamilyVmMmapSmallInv

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.UserAlloc (stack8)
open SlotModel.UserAlloc.Vm (StackWords)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

variable {u y : View}

theorem Checked.Vm.mmapEpilogueW {v : Addr} (pc : y.pc = 0x20ba75) (sp : y.regs[4] = 0x123fec0)
    (value : y.regs[0] = v) (h : StackWords u y.ram) :
    Journal.Cert 8 y (fun z => z.pc = 0x200cae ∧ z.regs[4] = 0x123ff20 ∧ z.regs[0] = v ∧
      z.regs[3] = u.regs[3] ∧ z.regs[5] = u.regs[5] ∧ z.regs[12] = u.regs[12] ∧
      z.regs[13] = u.regs[13] ∧ z.regs[14] = u.regs[14] ∧ z.regs[15] = u.regs[15] ∧ z.ram = y.ram) := by
  have rsp : y.regs[4] = 0x123fec0#64 := sp
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba75 rfl Mx.unchanged) with [rsp]
  all_goals try first | exact True.intro | (simp [noGuard]; done) | (direct_wide; done)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba79 rfl Mx.unchanged) with [h.bx]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba7a rfl Mx.unchanged) with [h.r12]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba7c rfl Mx.unchanged) with [h.r13]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba7e rfl Mx.unchanged) with [h.r14]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba80 rfl Mx.unchanged) with [h.r15]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba82 rfl Mx.unchanged) with [h.bp]
  · exact (stack8 (by decide) (by decide)).mono fun _ => SlotModel.Workspace.input
  refine AvoidCert.retTo (Mx.mark _ _ SlotModel.UserAlloc.ip20ba83 rfl Mx.unchanged)
    0x200cae (by decide) (by first | rfl | simp) ?_ ?_ ?_
  all_goals try direct_normalize
  · simpa [View.sp,View.reg] using (stack8 (p := 0x123ff18#64) (by decide)
      (by decide)).mono (Q := Inputs) (fun _ => SlotModel.Workspace.input)
  · simpa [View.sp,View.reg] using h.ret
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg]
  · simp [View.put,value]
  all_goals simp [View.put]

end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr fieldAddr field_nat role_inside)
open Kernel.Proofs.Direct.UserAlloc (kept brkArea)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtSchedule raxCell stateCell state_field rax_nat Reply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {s : Fin 16} {x u y : View}

structure MmapPosted (s : Fin 16) (u : View) (v : Addr) (z : View) : Prop extends AtSchedule z where
  value : WordAt z.ram (raxCell s) v
  frame : Frame (fun p => kept s p ∧ offResult s p ∧ Inputs p) u.ram z.ram
  brk : Frame (brkArea s) u.ram z.ram

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
