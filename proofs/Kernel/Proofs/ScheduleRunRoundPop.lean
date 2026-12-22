import Kernel.Proofs.ScheduleRunRoundStop

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {x y z : View} {first n d : Nat} {i v : Fin 16} {ret value : Addr}
    {idle : Bool}

structure ScanReturn (idle : Bool) (ret value : Addr) (x : View) : Prop where
  pc : x.pc = scanRet idle
  sp : x.regs[4] = scanTop idle + 80
  ax : x.regs[0] = value
  tf : x.regs[3] = stackTF
  outer : memLoad x.ram 0x123ff48 64 = ret
  head : idle = true → memLoad x.ram 0x123ff08 64 = stackTF ∧ memLoad x.ram 0x123ff18 64 = 0x201f50

theorem ScanReturn.matched (h : ScanReturn idle ret value y) (mt : Matches y z) :
    ScanReturn idle ret value z := by
  refine ⟨mt.pc.trans h.pc,by rw [mt.regs,h.sp],by rw [mt.regs,h.ax],
    by rw [mt.regs,h.tf],(mt.mem.load (n := 64) (by direct_bounds)).trans h.outer,?_⟩
  intro eq
  exact ⟨(mt.mem.load (n := 64) (by direct_bounds)).trans (h.head eq).1,
    (mt.mem.load (n := 64) (by direct_bounds)).trans (h.head eq).2⟩

theorem scan_pop (a : AtPop idle first ret value x) (small : (value.setWidth 32).setWidth 64 = value) :
    Cert 9 x (fun y => ScanReturn idle ret value y ∧ y.ram = x.ram) := by
  apply Cert.atPc a.pc
  slot_step ip20860b with [a.picked,small]
  slot_step ip20860d with [a.sp]
  slot_step ip208611 with [a.stack.tf]
  · cases idle <;> simp [scanTop] <;> direct_bounds
  slot_step ip208612 with [BitVec.add_assoc]
  · cases idle <;> simp [scanTop] <;> direct_bounds
  slot_step ip208614 with [BitVec.add_assoc]
  · cases idle <;> simp [scanTop] <;> direct_bounds
  slot_step ip208616 with [BitVec.add_assoc]
  · cases idle <;> simp [scanTop] <;> direct_bounds
  slot_step ip208618 with [BitVec.add_assoc]
  · cases idle <;> simp [scanTop] <;> direct_bounds
  slot_step ip20861a with [BitVec.add_assoc]
  · cases idle <;> simp [scanTop] <;> direct_bounds
  refine Cert.retTo ip20861b (scanRet idle) (by cases idle <;> decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · cases idle <;> simp [scanTop] <;> direct_bounds
  · exact a.stack.back
  apply Cert.done
  exact ⟨⟨rfl,by simp [BitVec.add_assoc],by simp,by simpa using a.stack.tf,
    a.stack.outer,a.stack.head⟩,rfl⟩

theorem scan_none (pc : x.pc = 0x208606) (sp : x.regs[4] = scanTop idle)
    (stack : ScanWords idle first ret x.ram) :
    Cert 10 x (fun y => ScanReturn idle ret 0xffffffff y ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip208606 with []
  exact scan_pop (first := first) ⟨rfl,by simpa using sp,by simp,stack⟩ rfl

def scanSteps (d : Nat) : Nat := 20 + (12*d+9) + 9

theorem scan_to_slot (h : RoundEntry ret x) (seed : scanFirst x.ram = first)
    (r : RunAt first 0 d v x.ram) :
    Cert (scanSteps d) x (fun y =>
      ScanReturn false ret (slotNum v) y ∧ Frame OutsideScan x.ram y.ram) := by
  have route := try_round h seed
  rw [r.cost 16 rfl,Nat.sub_zero] at route
  apply Cert.bind (m := 9) route
  rintro y ⟨stop,fr⟩
  apply (scan_pop (stop.picked (r.frame fr)) (slot_low v)).weaken
  rintro z ⟨back,mem⟩
  exact ⟨back,by rw [mem]; exact fr⟩

end Kernel.Proofs.Direct.SlotModel.Schedule

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
registry_journal SlotModel.Schedule.scan_to_slot
registry_journal SlotModel.Schedule.scan_none
end Kernel.Proofs.Registry.PC.Journal
