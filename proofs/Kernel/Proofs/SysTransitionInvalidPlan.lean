import Kernel.Proofs.SysTransitionInvalidReturn
import Kernel.Proofs.SlotModelSelected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule (stackTF procAddr)
open Kernel.Proofs.Direct.ProcessRun (lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b : PlatformState} {i : Fin 16} {ret : Addr} {x y z : View}

structure BadStart (i : Fin 16) (x z : View) : Prop where
  pc : z.pc = 0x200f70
  sp : z.regs[4] = 0x123ff28
  proc : z.regs[7] = procAddr i
  status : z.regs[6] = 11
  bx : z.regs[3] = stackTF
  ret : memLoad z.ram 0x123ff28 64 = 0x200dc1
  outer : memLoad z.ram 0x123ff48 64 = 0x2071d0
  current : ramReadU32 z.ram lm.currentSlotAddr = i.val.toUInt32
  guards : Frame GuardBytes x.ram z.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem AtBadExit.start (h : AtBadExit i ret x y)
    (cur : ramReadU32 x.ram lm.currentSlotAddr = i.val.toUInt32)
    (mt : Matches y z) : BadStart i x z := by
  have guards := h.guards.trans (mt.mem.mono fun _ hp => hp.input)
  obtain ⟨_,_,_,_,call⟩ := h.called
  refine ⟨mt.pc.trans call.pc,by rw [mt.regs,call.sp],by rw [mt.regs,call.proc],
    by rw [mt.regs,call.status],by rw [mt.regs,call.bx],?_,?_,(same_current guards).trans cur,guards⟩
  · exact (mt.mem.load (by direct_bounds)).trans call.ret.read
  · exact (mt.mem.load (by direct_bounds)).trans call.outer.read

theorem FastSelection.invalidPlan (a : FastSelection i ret (view b))
    (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i b)
    (cur : ramReadU32 b.cpu.external lm.currentSlotAddr = i.val.toUInt32)
    (bad : ¬ CanResume i b.cpu.external) :
    Resume.PlanCost e sig (KernelChecked w e sig) (badExitCost i b.cpu.external) k b
      (fun _ c => SlotModel.Selected w e i c ∧ Kept b c ∧ DataKept b c ∧
        BadStart i (view b) (view c)) := by
  apply (sel.follow he (a.invalid cur bad) (.refl _) (fun _ q => q.tables)).weaken
  rintro _ _ ⟨s,keep,data,_,h,mt⟩
  exact ⟨s,keep,data,h.start cur mt⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem BadStart.reschedule {u v : View} (h : BadStart i x z)
    (out : ProcessRun.ExitRestored z.regs 0x123ff00 0x200dc1 u v)
    (frame : Frame (Window 0x123ff48 8) z.ram u.ram) :
    Cert 5 v (fun t => Reschedule t ∧ t.ram = v.ram) := by
  apply bad_unwind out.pc out.sp (out.bx.trans h.bx)
  rw [out.ram]
  exact (frame.load (a := 0x123ff48) (n := 64) ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩).trans h.outer

end Kernel.Proofs.Direct.SlotModel.SysTransition
