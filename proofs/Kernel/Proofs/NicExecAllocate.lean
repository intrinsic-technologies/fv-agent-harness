import Kernel.Proofs.NicExecForms
import Kernel.Proofs.NicExecStack

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

theorem ip208ca7 : Site 0x208ca7 (Form.subImm32 0x48 0xec 0x118) :=
  ⟨Form.subImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.subImm32_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208cae : Site 0x208cae (Form.imm32X 0x41 0xbe 0xa8000040) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208cb4 : Site 0x208cb4 (Form.legacyStoreImm32 (.rip 0x421d1e) 1) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm32_local _ _, by decide +kernel, by intro s t; rfl⟩

structure Allocated (x y : View) : Prop where
  pc : y.pc = 0x208cbe
  sp : y.regs[4] = 0x123fe90
  bp : y.regs[5] = 0x123ffd0
  base : y.regs[14] = 0xa8000040
  keep : KeepsRegs [4,14] x.regs y.regs
  ram : y.ram = memStore x.ram 0x62a9dc 1#32

variable {x y : View} {r : Regs}

theorem storeRip32 {n : Nat} {Q : View → Prop} {pc : Addr} {d v : BitVec 32}
    (site : Site pc (Form.legacyStoreImm32 (.rip d) v)) (a next : Addr)
    (hd : pc+10+d.signExtend 64 = a) (hf : pc+10 = next)
    (ip : x.pc = pc) (safe : Inside Workspace a 4)
    (cont : Cert n ⟨next,x.regs,x.flags,memStore x.ram a v⟩ Q) : Cert (n+1) x Q := by
  refine .issue site ip ?_ fun _ => ?_
  · change Inside Workspace (x.pc+10+d.signExtend 64) 4
    rw [ip,hd]
    exact safe
  · change Cert n ⟨x.pc+10,x.regs,x.flags,
      memStore x.ram (x.pc+10+d.signExtend 64) (v.signExtend 32)⟩ Q
    rw [ip,hd,hf,BitVec.signExtend_eq]
    exact cont

theorem allocate (pc : x.pc = 0x208ca7) (sp : x.regs[4] = 0x123ffa8)
    (bp : x.regs[5] = 0x123ffd0) : Cert 3 x (Allocated x) := by
  apply Cert.atPc pc
  reg_step ip208ca7 with [Form.subImm32,Form.sub_value]
  reg_step ip208cae with [Form.imm32X]
  refine storeRip32 ip208cb4 0x62a9dc 0x208cbe (by decide +kernel) (by decide)
    rfl (by direct_guard []) ?_
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp [sp]
  · simp [bp]
  · simp
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2]

theorem Allocated.result (h : Allocated x y) : memLoad y.ram 0x62a9dc 32 = 1 := by
  rw [h.ram]
  exact read_back _ _ _ (by decide) (by decide)

theorem Allocated.frame (h : Allocated x y) :
    Frame (fun p => ¬ Window 0x62a9dc 4 p) x.ram y.ram := by
  rw [h.ram]
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide) (fun _ hp lo hi => hp ⟨lo,hi⟩)

theorem Allocated.saved (h : Allocated x y) (words : Saved r x.ram) : Saved r y.ram := by
  apply words.frame
  exact h.frame.mono (by intro p hp; unfold Window at *; omega)

end Kernel.Proofs.Direct.NicExec
