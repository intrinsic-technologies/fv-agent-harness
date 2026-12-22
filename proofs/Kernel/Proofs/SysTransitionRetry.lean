import Kernel.Proofs.SysTransitionFresh
import Kernel.Proofs.SysTransitionReload

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule (procAddr procTF cell)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip20857e : Site 0x20857e (Form.lea 0x49 7 (.base 14 (.d32 0x20d210))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208585 : Site 0x208585 (Form.call 0xfffffcf6) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

structure Retry (i : Fin 16) (sp : Addr) (x : View) : Prop where
  pc : x.pc = 0x20857e
  off : x.regs[14] = Schedule.stride i
  stack : sp = 0x123fec8 ∨ sp = 0x123fea8
  top : x.regs[4] = sp+8

structure RetryCaller (i : Fin 16) (sp : Addr) (x y : View) : Prop extends Caller i 0x20858a y where
  stack : sp = 0x123fec8 ∨ sp = 0x123fea8
  spAt : y.regs[4] = sp
  keep : KeepsRegs [4,7] x.regs y.regs
  mem : y.ram = memStore x.ram sp 0x20858a#64

variable {i : Fin 16} {sp : Addr} {x y z : View}

theorem RetryCaller.ofCall (h : Retry i sp x) (pc : y.pc = 0x208280)
    (arg : y.regs[7] = procAddr i) (top : y.regs[4] = sp)
    (keep : KeepsRegs [4,7] x.regs y.regs) (mem : y.ram = memStore x.ram sp 0x20858a#64) :
    RetryCaller i sp x y := by
  refine ⟨⟨pc,arg,?_,?_,?_,by decide⟩,h.stack,top,keep,mem⟩
  · rw [top]; rcases h.stack with rfl | rfl <;> decide
  · rw [top]; rcases h.stack with rfl | rfl <;> decide
  · rw [top,mem]; exact word64_at _ _ _

theorem Retry.call (h : Retry i sp x) : Cert 2 x (RetryCaller i sp x) := by
  apply Cert.atPc h.pc
  slot_step ip20857e with [h.off,proc_addr]
  refine Cert.call ip208585 0x208280 0x20858a (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · rcases h.stack with rfl | rfl <;> slot_guard [h.top]
  apply Cert.done
  refine RetryCaller.ofCall h rfl (by simp) (by simp [h.top,BitVec.add_sub_cancel]) ?_ (by simp [h.top,BitVec.add_sub_cancel])
  intro j hj away
  simp at away
  simp [Ne.symm away.1,Ne.symm away.2]

theorem RetryCaller.frame (a : RetryCaller i sp x y) :
    Frame (fun p => ¬Window sp.toNat 8 p) x.ram y.ram := by
  rw [a.mem]
  refine Frame.afterWrite _ _ _ (Frame.refl _) ?_ (fun _ hp lo hi => hp ⟨lo,hi⟩)
  rcases a.stack with rfl | rfl <;> decide

theorem RetryCaller.read (a : RetryCaller i sp x y) (off : Nat) (bound : off+8 ≤ 912) :
    saved y off = memLoad x.ram (procAddr i + bump off) 64 := by
  unfold saved
  rw [a.proc,a.mem]
  apply read_past
  have nat : (procAddr i + bump off).toNat = 0x20d210 + 912*i.val + off :=
    ProcessRun.field_nat i (by omega)
  unfold Separate
  rw [nat]
  rcases a.stack with rfl | rfl <;> simp only [BitVec.reduceToNat] <;> omega

theorem RetryCaller.savedAt (a : RetryCaller i sp x y) (k : Nat) (small : k < 22) :
    saved y (512+8*k) = procWord i x.ram k := by
  rw [a.read _ (by omega),← bump_add,← BitVec.add_assoc]
  rfl

end Kernel.Proofs.Direct.SlotModel.SysTransition
