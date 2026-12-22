import Kernel.Proofs.HighCopyStackRxSites
import Kernel.Proofs.HighCopyStackTxEntry

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.SlotModel.DwordCompare (rxArea Area)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

namespace HighCopy.Rx
variable {x y : View} {len : Nat} {cap : Addr}

theorem count_value (fits : len ≤ 2048) (cap : Addr) :
    (if condHolds 7 (cmpSpec (bump len) cap) then cap.setWidth 32
      else (bump len).setWidth 32).setWidth 64 = bump (min len cap.toNat) := by
  have small : (bump len).toNat = len := Nat.mod_eq_of_lt (by omega : len < 2^64)
  simp only [PrepParams.cmp_ja,small,decide_eq_true_eq]
  apply BitVec.eq_of_toNat_eq
  split <;> simp only [bump,BitVec.toNat_setWidth,BitVec.toNat_ofNat] <;> omega

structure Limited (x : View) (len : Nat) (cap : Addr) (y : View) : Prop where
  pc : y.pc = 0x2097cf
  count : y.regs[3] = bump (min len cap.toNat)
  keep : KeepsRegs [0,3] x.regs y.regs
  ram : y.ram = x.ram

theorem limit (ip : x.pc = 0x2097c5) (bp : x.regs[5] = 0x123ff10)
    (bx : x.regs[3] = bump len) (fits : len ≤ 2048)
    (size : memLoad x.ram 0x123fee0 64 = cap) : Cert 3 x (Limited x len cap) := by
  apply Cert.atPc ip
  slot_step ip2097c5 with [bp,size]
  · exact (rxArea.inside.mono fun _ => Workspace.input).sub 16 8 (by decide)
  slot_step ip2097c9 with [bx,size]
  slot_step ip2097cc with [Direct.PrepMap.cmov32,bx,size,StatusFlags.ofRFLAGS_store]
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · rw [Vector.getElem_set_self]
    subst cap
    exact count_value fits _
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

theorem scratch : Area 0x123fe80 80 := ⟨by decide,by decide⟩

structure Called (x y : View) : Prop where
  pc : y.pc = 0x205b90
  sp : y.regs[4] = 0x123fec8
  proc : y.regs[7] = memLoad x.ram 0x123fed8 64
  dest : y.regs[6] = memLoad x.ram 0x123fed0 64
  src : y.regs[2] = x.regs[12]
  count : y.regs[1] = x.regs[3]
  keep : KeepsRegs [1,2,4,6,7] x.regs y.regs
  ram : y.ram = memStore x.ram 0x123fec8 (0x2097e5#64)

theorem issueCall (ip : x.pc = 0x2097d2) (bp : x.regs[5] = 0x123ff10)
    (sp : x.regs[4] = 0x123fed0) : Cert 5 x (Called x) := by
  apply Cert.atPc ip
  slot_step ip2097d2 with [bp]
  · exact (rxArea.inside.mono fun _ => Workspace.input).sub 8 8 (by decide)
  slot_step ip2097d6 with [bp]
  · exact (rxArea.inside.mono fun _ => Workspace.input).sub 0 8 (by decide)
  slot_step ip2097da with []
  slot_step ip2097dd with []
  refine Cert.call ip2097e0 0x205b90 0x2097e5 (by decide +kernel) rfl (by decide) rfl ?_ ?_
  · simp [View.sp,View.reg,sp]
    exact scratch.inside.sub 72 8 (by decide)
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [View.sp,View.put,View.reg,sp]
  · simp [View.put]
  · simp [View.put]
  · simp [View.put]
  · simp [View.put]
  · intro j hj keep
    simp at keep
    simp [View.put,Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,
      Ne.symm keep.2.2.2.1,Ne.symm keep.2.2.2.2]
  · simp [View.sp,View.reg,sp]

structure Repost (x y : View) : Prop where
  pc : y.pc = 0x209817
  answer : y.regs[0] = if x.regs[0] = 0 then x.regs[3] else 0xfffffffffffffff2
  keep : KeepsRegs [0] x.regs y.regs
  ram : y.ram = x.ram

theorem repost (ip : x.pc = 0x2097e5) : Cert 4 x (Repost x) := by
  apply Cert.atPc ip
  slot_step ip2097e5 with []
  slot_step ip2097e8 with []
  slot_step ip2097ef with [StatusFlags.ofRFLAGS_store]
  refine Cert.jump ip2097f3 0x209817 (by decide +kernel) (by decide) rfl (.done ?_)
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
    change (if (x.regs[0] &&& x.regs[0] == 0) then x.regs[3] else 0xfffffffffffffff2) = _
    simp [BitVec.and_self]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

end HighCopy.Rx

namespace StackOnly
highcopy_stack_rule HighCopy.Rx.limit
highcopy_stack_rule HighCopy.Rx.issueCall
highcopy_stack_rule HighCopy.Rx.repost
end StackOnly
end Kernel.Proofs.Direct.SlotModel
