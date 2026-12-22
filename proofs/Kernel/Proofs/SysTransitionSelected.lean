import Kernel.Proofs.SysTransitionRestore
import Kernel.Proofs.SysTransitionLanding
import Kernel.Proofs.ScheduleRunSlotSave
import Kernel.Proofs.ScheduleRunFinish

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86.Machine X86Proofs
open Kernel.Proofs.Direct.Schedule (stackTF procTF cell)
open Kernel.Proofs.Direct.SlotModel.Schedule (AtFrame Restored)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {i : Fin 16} {ret : Addr}

theorem exit_jump (pc : x.pc = 0x2070b2 ∨ x.pc = 0x2071d0) :
    Cert 1 x (fun y => y = {x with pc := 0x2070b7}) := by
  rcases pc with a | b
  · exact to_exit a
  · exact Cert.jump ip2071d0 0x2070b7 (by decide +kernel) (by decide) b (.done rfl)

theorem fast_exit (pc : x.pc = 0x2070b2 ∨ x.pc = 0x2071d0) (sp : x.regs[4] = stackTF)
    (mode : x.regs[0] = 0) :
    Cert 5 x (fun y => y.pc = 0x2070c8 ∧ y.regs[7] = 0x123ff50 ∧ y.ram = x.ram) := by
  refine (exit_jump pc).bind (m := 4) ?_
  rintro z hz
  subst z
  refine (Schedule.trap_sysret (x := {x with pc := 0x2070b7}) rfl mode).weaken fun _ q => ⟨q.pc,?_,q.ram⟩
  rw [q.regs]
  simp [View.put,sp,stackTF]

theorem selected_sysret (h : Restored i ret x y) (jump : ret = 0x2070b2 ∨ ret = 0x2071d0)
    (mode : y.regs[0] = 0) (ok : ValidReturn y.ram) : Cert 31 y (Prepared y.ram) := by
  refine (fast_exit (by rw [h.pc]; exact jump) h.sp mode).bind (m := 26) ?_
  rintro _ ⟨pc,tf,ram⟩
  have p := prepare_sysret pc tf (by rw [ram]; exact ok)
  rw [ram] at p
  exact p

theorem selected_bad (h : Restored i ret x y) (jump : ret = 0x2070b2 ∨ ret = 0x2071d0)
    (mode : y.regs[0] = 0) (bad : ¬ValidReturn y.ram) :
    Cert (5 + rejectionCost y.ram) y (AtFrame y.ram 0x2071c8) := by
  refine (fast_exit (by rw [h.pc]; exact jump) h.sp mode).bind (m := rejectionCost y.ram) ?_
  rintro _ ⟨pc,tf,ram⟩
  have p := reject_sysret pc tf (by rw [ram]; exact bad)
  rw [ram] at p
  exact p

theorem Prepared.rax (p : Prepared y.ram z) (h : Restored i ret x y) :
    z.regs[0] = memLoad x.ram (procTF i + 112) 64 := p.regs.r0.trans h.rax

end Kernel.Proofs.Direct.SlotModel.SysTransition
