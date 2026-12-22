import Kernel.Proofs.RoleLoaderSysArchActive
import Kernel.Proofs.ScheduleRunPrctl

namespace Kernel.Proofs.Direct.SlotModel.SysArch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

structure ArchDone (y z : View) (bp : Addr) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = 0x123ff20
  value : z.regs[0] = 0
  rbp : z.regs[5] = bp
  keep : KeepsRegs [0,4,5] y.regs z.regs
  ram : z.ram = y.ram

theorem afterWrite (y : View) (bp : Addr) (pc : y.pc = 0x207530) (sp : y.regs[4] = 0x123ff08)
    (w1 : memLoad y.ram 0x123ff08 64 = 0x2013e6) (w2 : memLoad y.ram 0x123ff10 64 = bp)
    (w3 : memLoad y.ram 0x123ff18 64 = 0x200cae) :
    History.Safe.Proof 4 y (fun z => ArchDone y z bp) := by
  apply AvoidCert.atPc pc
  refine AvoidCert.retTo (stamp _ _ Direct.Schedule.ip207530 rfl sameMx) 0x2013e6 (by decide) rfl
    ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · rw [sp]
    exact w1
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013e6 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip2013e8 rfl sameMx) with [sp,w2]
  · slot_guard []
  refine AvoidCert.retTo (stamp _ _ SlotModel.ProcessRun.ip2013e9 rfl sameMx) 0x200cae (by decide) rfl
    ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  · exact w3
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,by simp; exact w2,?_,rfl⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]

theorem afterReply (y : View) (bp : Addr) (i : Fin 16) (pc : y.pc = 0x207530)
    (sp : y.regs[4] = 0x123ff08)
    (w1 : memLoad y.ram 0x123ff08 64 = 0x2013e6) (w2 : memLoad y.ram 0x123ff10 64 = bp)
    (w3 : memLoad y.ram 0x123ff18 64 = 0x200cae)
    (bx : y.regs[3] = Direct.Schedule.stackTF) (stride : y.regs[15] = SlotModel.Schedule.stride i)
    (ret : memLoad y.ram 0x123ff48 64 = 0x2070b2) (ready : memLoad y.ram (stateCell i) 32 = 1) :
    History.Safe.Proof 18 y (fun v => AtSchedule v ∧ v.ram = memStore y.ram (raxCell i) (0 : Addr)) := by
  apply AvoidCert.bind (k := 14) (afterWrite y bp pc sp w1 w2 w3)
  intro z d
  have reply : Reply i z := ⟨d.pc,d.sp,(d.keep 3 (by decide) (by decide)).trans bx,
    (d.keep 15 (by decide) (by decide)).trans stride⟩
  apply (History.Safe.Reply.nonblocking reply (by rw [d.ram]; exact ret) (by rw [d.ram]; exact ready)
    (by rw [d.value]; decide)).weaken
  rintro v ⟨sched,eq⟩
  exact ⟨sched,by rw [eq,d.ram,d.value]⟩

end Kernel.Proofs.Direct.SlotModel.SysArch
