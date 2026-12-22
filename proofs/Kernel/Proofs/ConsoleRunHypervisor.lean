import Kernel.Proofs.FsRecoveryInodeForms
import Kernel.Proofs.ConsoleRunCall

namespace Kernel.Proofs.Direct.Console.Leaf
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20a15d : Site 0x20a15d (Form.call 0xffffe984) :=
  ⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip208ae6 : Site 0x208ae6 (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide),Form.push_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip208ae7 : Site 0x208ae7 (Form.imm32 0xb8 1) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208aee : Site 0x208aee (Form.move32 0xc8) :=
  ⟨Form.move32_ok _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208af0 : Site 0x208af0 (FsRecovery.Inode.shr32 0xe8 31) :=
  ⟨FsRecovery.Inode.shr32_ok _ _ rfl rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip208af3 : Site 0x208af3 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide),Form.pop_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip208af4 : Site 0x208af4 Form.ret :=
  ⟨Form.ret_ok,Form.ret_local,by decide +kernel,by intro s t; rfl⟩

variable {x y : View} {bx : Addr} {v : BitVec 32}

structure Before (x y : View) : Prop where
  pc : y.pc = 0x208aec
  sp : y.regs[4] = 0x123fd30
  ax : y.regs[0].setWidth 32 = 1
  keep : KeepsRegs [0,4] x.regs y.regs
  ram : y.ram = Wait.save x.ram 0x20a162 x.regs[3]

theorem enter (ip : x.pc = 0x20a15d) (sp : x.regs[4] = 0x123fd40) :
    NicExec.GuardCert 3 x (Before x) := by
  refine NicExec.GuardCert.call ip20a15d 0x208ae6 0x20a162 rfl rfl (by decide) ip ?_ ?_ ?_
  · direct_normalize
    direct_guard [sp]
  · change 0x62a9dc ≤ (x.regs[4] - 8).toNat
    rw [sp]; decide
  guard_step ip208ae6 with [sp]
  · direct_guard [sp]
  console_read ip208ae7
  refine .done ⟨rfl,?_,?_,?_,?_⟩
  · simp
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)
  · simp [Wait.save]

theorem shifted (u : BitVec 32) :
    (u >>> 31).setWidth 64 = (if u.getLsbD 31 then 1 else 0) := by
  bv_kernel

theorem shift_value (old : StatusFlags) (ofl af : Bool) (c : Nat) (u : BitVec 32) :
    (shrSpec old ofl af c u).1 = u >>> c := rfl

theorem low (u : BitVec 32) : (u.setWidth 64).setWidth 32 = u := by bv_kernel

structure After (x : View) (bx : Addr) (hv : Bool) (y : View) : Prop where
  pc : y.pc = 0x20a162
  sp : y.regs[4] = 0x123fd40
  saved : y.regs[3] = bx
  ax : y.regs[0] = if hv then 1 else 0
  keep : KeepsRegs [0,3,4] x.regs y.regs
  ram : y.ram = x.ram

theorem leave (ip : x.pc = 0x208aee) (sp : x.regs[4] = 0x123fd30)
    (stack : Wait.Saved 0x20a162 bx x.ram) (cx : x.regs[1] = v.setWidth 64) :
    NicExec.GuardCert 4 x (After x bx (v.getLsbD 31)) := by
  apply NicExec.GuardCert.atPc ip
  guard_step ip208aee with [cx,low]
  guard_step ip208af0 with [FsRecovery.Inode.shr32,shift_value,low]
  console_read ip208af3
  · direct_guard [sp]
  refine returnTo ip208af4 0x20a162 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [sp]
  · rw [sp]; exact stack.pc
  refine .done ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp [sp]
  · simpa [sp] using stack.base
  · simpa using shifted v
  · intro j hj ne
    simp at ne
    simp (disch := omega)

end Kernel.Proofs.Direct.Console.Leaf
