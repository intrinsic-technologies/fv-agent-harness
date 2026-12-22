import Kernel.Proofs.SysTransitionReload
import Kernel.Proofs.TrapLandingSave

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86.Machine X86Proofs
open Kernel.Proofs.Direct.Schedule (stackTF)
open Kernel.Proofs.Direct.SlotModel.Schedule (Restored AtFrame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {i : Fin 16}

theorem fault_exit (pc : y.pc = 0x20749b) (sp : y.regs[4] = stackTF)
    (mode : y.regs[0] = 0) :
    Cert 5 y (fun z => z.pc = 0x2070c8 ∧ z.regs[7] = 0x123ff50 ∧ z.ram = y.ram) := by
  refine (TrapLanding.to_exit pc).bind (m := 4) ?_
  rintro z hz
  subst z
  refine (Schedule.trap_sysret (x := {y with pc := 0x2070b7}) rfl mode).weaken fun _ q =>
    ⟨q.pc,?_,q.ram⟩
  rw [q.regs]
  simp [View.put,sp,stackTF]

theorem fault_sysret (h : Restored i 0x20749b x y)
    (mode : y.regs[0] = 0) (ok : CanResume i x.ram) :
    Cert 31 y (Reloaded i 0x20749b x) := by
  refine (fault_exit h.pc h.sp mode).bind (m := 26) ?_
  rintro _ ⟨pc,tf,ram⟩
  have p := prepare_sysret pc tf (by rw [ram]; exact (restored_valid h).mpr ok)
  rw [ram] at p
  exact p.weaken fun _ q => ⟨y,h,q⟩

theorem fault_bad (h : Restored i 0x20749b x y) (mode : y.regs[0] = 0)
    (bad : ¬CanResume i x.ram) :
    Cert (5 + rejectionCost y.ram) y (AtFrame y.ram 0x2071c8) := by
  refine (fault_exit h.pc h.sp mode).bind (m := rejectionCost y.ram) ?_
  rintro _ ⟨pc,tf,ram⟩
  have p := reject_sysret pc tf (by rw [ram]; exact fun good => bad ((restored_valid h).mp good))
  rw [ram] at p
  exact p

end Kernel.Proofs.Direct.SlotModel.SysTransition
