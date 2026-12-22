import Kernel.Proofs.ScheduleRunPrctl
import Kernel.Proofs.UserMapRunUnmap

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure UnmapDone (s : Fin 16) (bp ret : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = bp+16
  regs : KeepsRegs [0,1,2,4,6,7,8] x.regs y.regs
  reset : ∃ z, Unmapped s bp ret x z ∧ y.ram = z.ram

def unmapCost (m : Ram) (s : Fin 16) := 131094 + if current m s then 5 else 2

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b : PlatformState} {x y z : View} {s : Fin 16} {bp ret : Addr}

theorem Unmapped.done (p : Unmapped s bp ret x y) (other : ¬current x.ram s = true) :
    UnmapDone s bp ret x y :=
  ⟨p.pc.trans (ite_eq_right other),p.sp.trans (ite_eq_right other),p.regs,y,p,rfl⟩

theorem Unmapped.returned (p : Unmapped s bp ret x y) (same : current x.ram s = true)
    (r : Schedule.Back y ret z) : UnmapDone s bp ret x z := by
  refine ⟨r.pc,?_,p.regs.trans (r.keep.mono (by simp)),y,p,r.ram⟩
  rw [r.sp,p.sp,ite_eq_left same,BitVec.add_assoc]
  rfl

theorem UnmapDone.frame (p : UnmapDone s bp ret x y) :
    Frame (outsideReset s bp) x.ram y.ram := by
  obtain ⟨z,q,h⟩ := p.reset
  rw [h]; exact q.frame

theorem UnmapDone.count (p : UnmapDone s bp ret x y) : WordAt y.ram (countAddr s) 0 := by
  obtain ⟨z,q,h⟩ := p.reset
  rw [h]; exact q.count

theorem UnmapDone.installed (p : UnmapDone s bp ret x y) : SlotInit.Installed s y.ram := by
  obtain ⟨z,q,h⟩ := p.reset
  rw [h]; exact q.installed

theorem UnmapDone.actual (p : UnmapDone s bp ret x y) (mt : Matches y z) :
    SlotInit.Installed s z.ram ∧ WordAt z.ram (countAddr s) 0 ∧
    Frame (fun a => outsideReset s bp a ∧ Inputs a) x.ram z.ram := by
  have word : Inside Inputs (countAddr s) 8 := (count_workspace s).mono fun _ => .inl
  exact ⟨p.installed.frame (mt.mem.mono fun a h => Direct.Inputs.tables (UserState.pages_area s a h)),
    p.count.frame mt.mem word.byte,
    Frame.trans (p.frame.mono fun _ h => h.1) (mt.mem.mono fun _ h => h.2)⟩

end Kernel.Proofs.Direct.UserMap
