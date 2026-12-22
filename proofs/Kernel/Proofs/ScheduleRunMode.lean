import Kernel.Proofs.ScheduleRunRestore
import Kernel.Proofs.RandomRunLoad
import Kernel.Proofs.RoleLoaderContext

namespace Kernel.Proofs.Direct.SlotModel
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

slot_rule RandomRun.load32X_ok

namespace Schedule

theorem ip201fe1 :
    Site 0x201fe1 (Direct.RandomRun.load32X 0x41 0 (.sib 12 none 0 (.d32 0x20d4dc))) :=
  ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,Direct.RandomRun.load32X_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip201fe9 :
    Site 0x201fe9 (Form.storeImm32 0x41 (.sib 12 none 0 (.d32 0x20d4dc)) 0) :=
  ⟨Form.storeImm32_ok _ _ _ (by unfold RexNoWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,Form.storeImm32_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip201ff5 : Site 0x201ff5 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201ff6 : Site 0x201ff6 (Form.popX 0x41 0x5c) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201ff8 : Site 0x201ff8 (Form.popX 0x41 0x5e) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201ffa : Site 0x201ffa (Form.popX 0x41 0x5f) :=
  ⟨Form.popX_ok _ _ (by unfold RexPrefix; decide) (by decide),
    Form.popX_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201ffc : Site 0x201ffc (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201ffd : Site 0x201ffd Form.ret :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

def modeAddr (i : Fin 16) : Addr := procAddr i + 0x2cc

theorem mode_nat (i : Fin 16) : (modeAddr i).toNat = 0x20d4dc + 912*i.val := by
  have h : (procAddr i).toNat = 0x20d210 + 912*i.val := RoleLoader.proc_nat i
  have u : (modeAddr i).toNat = (procAddr i).toNat + 0x2cc :=
    addr_sum _ 0x2cc (by omega)
  omega

theorem mode_addr (i : Fin 16) : stride i + 0x20d4dc#64 = modeAddr i := by
  apply BitVec.eq_of_toNat_eq
  rw [mode_nat,BitVec.add_comm]
  exact addr_sum 0x20d4dc (912*i.val) (by simp; omega)

theorem mode_inside (i : Fin 16) : Inside Workspace (modeAddr i) 4 := by
  unfold Inside
  rw [mode_nat]
  exact ⟨by omega,by omega,fun _ _ _ => .inl (by omega)⟩

structure Consumed (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x201ff5
  sp : y.regs[4] = x.regs[4]
  mode : y.regs[0] = (memLoad x.ram (modeAddr i) 32).setWidth 64
  ram : y.ram = memStore x.ram (modeAddr i) 0#32

structure Returned (x : View) (ret : Addr) (y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = stackTF
  mode : y.regs[0] = x.regs[0]
  ram : y.ram = x.ram

variable {x y : View} {i : Fin 16} {ret : Addr}

theorem consume (pc : x.pc = 0x201fe1) (r12 : x.regs[12] = stride i) :
    Cert 2 x (Consumed i x) := by
  apply Cert.atPc pc
  slot_step ip201fe1 with [Direct.RandomRun.load32X,r12,mode_addr]
  · exact (mode_inside i).mono fun _ => Workspace.input
  slot_step ip201fe9 with [r12,mode_addr]
  · exact mode_inside i
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  all_goals simp

theorem unwind (pc : x.pc = 0x201ff5) (sp : x.regs[4] = 0x123ff20)
    (rd : memLoad x.ram 0x123ff48 64 = ret) (low : ret.toNat < 2^30) :
    Cert 6 x (Returned x ret) := by
  apply Cert.atPc pc
  slot_step ip201ff5 with [sp]
  · slot_guard [sp]
  slot_step ip201ff6 with [sp]
  · slot_guard [sp]
  slot_step ip201ff8 with [sp]
  · slot_guard [sp]
  slot_step ip201ffa with [sp]
  · slot_guard [sp]
  slot_step ip201ffc with [sp]
  · slot_guard [sp]
  refine Cert.retTo ip201ffd ret low rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · exact rd
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  all_goals simp [stackTF]

end Schedule
end Kernel.Proofs.Direct.SlotModel
