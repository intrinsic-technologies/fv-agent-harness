import Kernel.Proofs.SysTransitionSites208280
import Kernel.Proofs.SysTransitionSites2082ea
import Kernel.Proofs.SysTransitionSites20835e
import Kernel.Proofs.SysTransitionSites2083d3
import Kernel.Proofs.SysTransitionSites20843f
import Kernel.Proofs.SysTransitionSites2084d2

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def popped (x : View) :=
  Vector.set (x.put 4 (x.sp+8)) (gprIndex 5) (memLoad x.ram x.sp 64)

theorem popped_sp (x : View) : (popped x)[4] = x.sp+8 := by
  simp [popped,View.put]

theorem popped_bp (x : View) : (popped x)[5] = memLoad x.ram x.sp 64 := by
  simp [popped]

theorem popped_keep (x : View) : KeepsRegs [4,5] x.regs (popped x) := by
  intro j hj h
  simp at h
  simp [popped,View.put,Ne.symm h.1,Ne.symm h.2]

def TailCall (pc dst : Addr) : Prop :=
  ∀ ⦃x : View⦄, x.pc = pc → Inside Inputs x.sp 8 →
    Cert 2 x (fun y => y.pc = dst ∧ y.regs = popped x ∧ y.ram = x.ram ∧ y.flags = x.flags)

theorem tail_call {pc j dst : Addr} {d : BitVec 32}
    (pop : Site pc (Form.pop 0x5d)) (jump : Site j (Form.jmp32 d))
    (next : pc+1 = j) (toHandler : j+5+d.signExtend 64 = dst) (low : dst.toNat < 2^30) :
    TailCall pc dst := by
  intro x ip stack
  refine .issue pop ip stack fun _ => ?_
  change Cert 1 ⟨x.pc+1,popped x,x.flags,x.ram⟩ _
  rw [ip,next]
  exact Cert.jump jump dst toHandler low rfl (.done ⟨rfl,rfl,rfl,rfl⟩)

def returned (x : View) :=
  Vector.set (popped x) (gprIndex 4) (x.sp+16)

theorem epilogue {x : View} {ret : Addr}
    (ip : x.pc = 0x208298) (stack : Inside Inputs x.sp 8)
    (returnSlot : Inside Inputs (x.sp+8) 8) (word : memLoad x.ram (x.sp+8) 64 = ret)
    (low : ret.toNat < 2^30) :
    Cert 2 x (fun y => y.pc = ret ∧ y.regs = returned x ∧ y.ram = x.ram ∧
      y.regs[0] = x.regs[0] ∧ y.regs[4] = x.sp+16 ∧
      y.regs[5] = memLoad x.ram x.sp 64 ∧ y.regs[7] = x.regs[7]) := by
  refine .issue ip208298 ip stack fun _ => ?_
  change Cert 1 ⟨x.pc+1,popped x,x.flags,x.ram⟩ _
  rw [ip]
  have sp : (View.mk (0x208298+1) (popped x) x.flags x.ram).sp = x.sp+8 := popped_sp x
  refine Cert.retTo ip208299 ret low rfl ?_ ?_ ?_
  · rw [sp]; exact returnSlot
  · rw [sp]; exact word
  rw [sp,BitVec.add_assoc]
  refine .done ⟨rfl,rfl,rfl,?_,?_,?_,?_⟩
  all_goals simp [View.put,popped]

end Kernel.Proofs.Direct.SlotModel.SysTransition
