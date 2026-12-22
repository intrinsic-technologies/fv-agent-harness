import Kernel.Proofs.NicAdminRequestSites
import Kernel.Proofs.NicExecGuard
import Kernel.Proofs.UserMapRunMasks

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View} {h : Nat}

structure Arguments (h : Nat) (x y : View) : Prop where
  pc : y.pc = 0x209d96
  ax : y.regs[0] = bump h
  base : y.regs[6] = 0x1601000
  reply : y.regs[12] = x.regs[6]
  count : y.regs[14] = (x.regs[1].setWidth 32).setWidth 64
  limit : y.regs[15] = x.regs[2]
  keep : KeepsRegs [0,6,12,14,15] x.regs y.regs
  ram : y.ram = x.ram

theorem loadTail {Q : View → Prop} (pc : x.pc = 0x209d8f) (hh : h < 13)
    (tail : memLoad x.ram 0x62a9e0 16 = BitVec.ofNat 16 h)
    (next : Q ⟨0x209d96,x.put 0 (bump h),x.flags,x.ram⟩) : GuardCert 1 x Q := by
  have address : (0x209d8f : Addr) + 7 + (0x420c4a#32).signExtend 64 = 0x62a9e0 := by
    decide +kernel
  have zero : (BitVec.ofNat 16 h).setWidth 64 = bump h :=
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
  refine GuardCert.issue ip209d8f pc ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.pc + 7 + (0x420c4a#32).signExtend 64) 2
    rw [pc,address]
    direct_guard []
  · apply GuardCert.done
    change Q ⟨x.pc + 7,x.put 0 ((memLoad x.ram
      (x.pc + 7 + (0x420c4a#32).signExtend 64) 16).setWidth 64),x.flags,x.ram⟩
    rw [pc,address,tail,zero]
    exact next

theorem arguments (pc : x.pc = 0x209d81) (hh : h < 13)
    (tail : memLoad x.ram 0x62a9e0 16 = BitVec.ofNat 16 h) :
    GuardCert 5 x (Arguments h x) := by
  apply GuardCert.atPc pc
  guard_step ip209d81 with [Form.move32X]
  guard_step ip209d84 with []
  guard_step ip209d87 with []
  guard_step ip209d8a with []
  refine loadTail rfl hh tail ?_
  refine ⟨rfl,by simp [View.put],by simp [View.put],by simp [View.put],
    by simp [View.put],by simp [View.put],?_,rfl⟩
  intro j hj keep
  simp at keep
  obtain ⟨a,b,c,d,f⟩ := keep
  simp [View.put,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm f]

theorem firstPass (hh : h < 13) :
    ((bump h).setWidth 32 &&& 31#32).setWidth 64 = bump h ∧
    ((bump h).setWidth 8 &&& 32#8) = 0 := by
  have all : ∀ i : Fin 13, ((bump i.val).setWidth 32 &&& 31#32).setWidth 64 = bump i.val ∧
      ((bump i.val).setWidth 8 &&& 32#8) = 0 := by decide +kernel
  exact all ⟨h,hh⟩

structure Indexed (h : Nat) (x y : View) : Prop where
  pc : y.pc = 0x209da4
  index : y.regs[13] = bump h
  owner : y.regs[3] = 1
  keep : KeepsRegs [3,13] x.regs y.regs
  ram : y.ram = x.ram

theorem index (pc : x.pc = 0x209d96) (hh : h < 13) (ax : x.regs[0] = bump h) :
    GuardCert 5 x (Indexed h x) := by
  apply GuardCert.atPc pc
  guard_step ip209d96 with [Form.move32X,ax]
  guard_step ip209d99 with [Form.imm83,Form.immGroup,Form.ImmMode.code,
    Form.ImmMode.width,Form.ImmMode.word,Form.ImmMode.rm,UserMap.and_value]
  guard_step ip209d9d with []
  guard_step EntryRestore.Nic.ip209d9f with [PrepPci.testAl,ax]
  guard_step ip209da1 with [Form.setByte,PrepCert.Form.setByte,PrepParams.byteWrite]
  refine .done ⟨rfl,?_,?_,?_,rfl⟩
  · simpa using (firstPass hh).1
  · have flag (af : Bool) (a b : BitVec 8) :
        condHolds 4#4 (testSpec af a b) = ((a &&& b) == 0#8) := rfl
    simp [flag,(firstPass hh).2]
    <;> rfl
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

end Kernel.Proofs.Direct.NicAdmin.Submit
