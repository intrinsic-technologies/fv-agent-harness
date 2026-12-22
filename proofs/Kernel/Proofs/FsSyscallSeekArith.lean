import Kernel.Proofs.FsSyscallSeekKind
import Kernel.Proofs.PrepMapSeekChoice

namespace Kernel.Proofs.Direct.SlotModel.SysSeek.Body
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open DwordCompare.Write (row position setPosition sizeNow sizeAddress)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {k : Fin 128}

theorem avoid_offset (k : Fin 128) (v : Addr) :
    Avoids ReleaseAll (Write.store (ofileAddr k.val + 16) v).journal := by
  have := ofileAddr_bounds k.isLt
  have off : (ofileAddr k.val + 16).toNat = (ofileAddr k.val).toNat + 16 :=
    addr_sum _ 16 (by omega)
  refine .store (.store ?_ ?_) ?_ (by rw [off]; omega)
  · unfold Separate
    rw [off]
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    rw [off]
    simp only [BitVec.reduceToNat]
    omega
  · rintro p hp (⟨j,role⟩ | ⟨q,_,used⟩)
    · have := j.isLt
      unfold Window at hp role
      rw [off] at hp
      omega
    · have := q.isLt
      unfold BootRow Window at hp used
      rw [off] at hp
      omega

theorem whenceSet (pc : x.pc = 0x202b97) :
    Cert 3 x (fun y => y.pc = (if x.regs[1] = 0 then 0x202bcd else 0x202ba3) ∧
      y.regs[0] = SysSeek.invalid ∧ KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202b97 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202b9e rfl unchanged) with []
  refine AvoidCert.jcc (mark _ _ ip202ba1 rfl unchanged) 0x202bcd 0x202ba3
    (by decide) (by decide) (by decide) rfl (.done ?_)
  refine ⟨?_,by simp [SysSeek.invalid],?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,PrepParams.test_je,beq_iff_eq]
    rfl
  intro j hj free
  have ne : 0 ≠ j := fun e => free (by simp [e])
  simp [ne]

theorem whenceEnd (pc : x.pc = 0x202ba3) :
    Cert 2 x (fun y => y.pc = (if x.regs[1] = 2 then 0x202bb9 else 0x202ba9) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202ba3 rfl unchanged) with []
  refine AvoidCert.jcc (mark _ _ ip202ba7 rfl unchanged) 0x202bb9 0x202ba9
    (by decide) (by decide) (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_je,beq_iff_eq]
  rfl

theorem whenceCur (pc : x.pc = 0x202ba9) :
    Cert 2 x (fun y => y.pc = (if x.regs[1] = 1 then 0x202baf else 0x202b95) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202ba9 rfl unchanged) with []
  refine AvoidCert.jcc (mark _ _ ip202bad rfl unchanged) 0x202b95 0x202baf
    (by decide) (by decide) (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,neq_branch,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not]
  rfl

theorem loadCur (pc : x.pc = 0x202baf) (ptr : x.regs[6] = ofileAddr k.val) :
    Cert 3 x (fun y => y.pc = 0x202bcd ∧ y.regs[1] = position x.ram k ∧
      KeepsRegs [1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202baf rfl unchanged) with [ptr]
  refine AvoidCert.jump (mark _ _ ip202bb3 rfl unchanged) 0x202bca (by decide) (by decide) rfl ?_
  slot_avoid_step (mark _ _ ip202bca rfl unchanged) with [ptr]
  · exact ((row k).sub 16 8 (by decide)).mono fun _ => Workspace.input
  apply AvoidCert.done
  refine ⟨rfl,by simp [position],?_,rfl⟩
  intro j hj free
  have ne : 1 ≠ j := fun e => free (by simp [e])
  simp [ne]

theorem loadEnd (pc : x.pc = 0x202bb9) (ptr : x.regs[6] = ofileAddr k.val)
    (bound : (ofObj x.ram k.val).toNat < 256) :
    Cert 4 x (fun y => y.pc = 0x202bcd ∧ y.regs[1] = sizeNow x.ram k ∧
      KeepsRegs [1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202bb9 rfl unchanged) with [ptr]
  · exact ((row k).sub 8 4 (by decide)).mono fun _ => Workspace.input
  slot_avoid_step (mark _ _ ip202bbc rfl unchanged) with [Direct.Form.mulImm32,
    Direct.Form.mul_value]
  slot_avoid_step (mark _ _ ip202bc3 rfl unchanged) with [Direct.Form.mul_value,sizeAddress]
  slot_avoid_step (mark _ _ ip202bca rfl unchanged) with [Direct.Form.mul_value,sizeAddress]
  · exact ((FsRecovery.Inode.inode bound).sub 8 8 (by decide)).mono fun _ => Workspace.input
  apply AvoidCert.done
  refine ⟨rfl,by simp [sizeNow,inoSize,ofObj],?_,rfl⟩
  intro j hj free
  have ne : 1 ≠ j := fun e => free (by simp [e])
  simp [ne]

theorem zero (pc : x.pc = 0x202bb5) :
    Cert 2 x (fun y => y.pc = 0x202bf2 ∧ y.regs[1] = 0 ∧ KeepsRegs [1] x.regs y.regs ∧
      y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202bb5 rfl unchanged) with []
  refine AvoidCert.jump (mark _ _ ip202bb7 rfl unchanged) 0x202bf2 (by decide) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,rfl⟩
  intro j hj free
  have ne : 1 ≠ j := fun e => free (by simp [e])
  simp [ne]

theorem addSign (pc : x.pc = 0x202bed) :
    Cert 2 x (fun y =>
      y.pc = (if (x.regs[1] + x.regs[2]).toInt < 0 then 0x202b95 else 0x202bf2) ∧
      y.regs[1] = x.regs[1] + x.regs[2] ∧ KeepsRegs [1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202bed rfl unchanged) with []
  refine AvoidCert.jcc (mark _ _ ip202bf0 rfl unchanged) 0x202b95 0x202bf2
    (by decide) (by decide) (by decide) rfl (.done ?_)
  refine ⟨?_,by simp,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,SysSeek.negative,decide_eq_true_eq]
    rw [BitVec.toInt_add]
    rfl
  intro j hj free
  have ne : 1 ≠ j := fun e => free (by simp [e])
  simp [ne]

theorem storeRet (pc : x.pc = 0x202bf2) (sp : x.regs[4] = 0x123ff10)
    (ptr : x.regs[6] = ofileAddr k.val) (top : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    Cert 4 x (fun y => y.pc = 0x200cae ∧ y.regs[4] = 0x123ff20 ∧ y.regs[0] = x.regs[1] ∧
      y.regs[5] = memLoad x.ram 0x123ff10 64 ∧ KeepsRegs [0,4,5] x.regs y.regs ∧
      y.ram = setPosition x.ram k x.regs[1]) := by
  have := ofileAddr_bounds k.isLt
  have off : (ofileAddr k.val + 16).toNat = (ofileAddr k.val).toNat + 16 :=
    addr_sum _ 16 (by omega)
  have keepTop : memLoad (setPosition x.ram k x.regs[1]) 0x123ff18 64 = 0x200cae := by
    refine (read_past _ _ _ _ _ ?_).trans top
    unfold Separate
    rw [off]
    simp only [BitVec.reduceToNat]
    omega
  have keepBp : memLoad (setPosition x.ram k x.regs[1]) 0x123ff10 64 =
      memLoad x.ram 0x123ff10 64 := by
    refine read_past _ _ _ _ _ ?_
    unfold Separate
    rw [off]
    simp only [BitVec.reduceToNat]
    omega
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202bf2 rfl unchanged) with [ptr]
  · exact (row k).sub 16 8 (by decide)
  · exact avoid_offset k _
  slot_avoid_step (mark _ _ ip202bf6 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202bf9 rfl unchanged) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (mark _ _ ip202bfa rfl unchanged) 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · simpa [sp,setPosition,ptr] using keepTop
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,?_,?_,?_⟩
  · simpa [sp,setPosition,ptr] using keepBp
  · intro j hj free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2.1,Ne.symm free.2.2]
  · simp [setPosition]

theorem low_and (af : Bool) (c1 c2 : Bool) :
    condHolds 5 (testSpec af (setccSpec c1) (setccSpec c2)) = (c1 && c2) := by
  cases af <;> cases c1 <;> cases c2 <;> rfl

theorem overflowTest (pc : x.pc = 0x202bcd) :
    Cert 8 x (fun y =>
      y.pc = (if SysSeek.overflow x.regs[1] x.regs[2] then 0x202b95 else 0x202bed) ∧
      KeepsRegs [7,8] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202bcd rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202bd0 rfl unchanged) with [Direct.PrepCert.Form.setByteX,
    Direct.PrepParams.byteWrite]
  slot_avoid_step (mark _ _ ip202bd4 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202bde rfl unchanged) with [Direct.Form.xor64,
    Direct.Form.regLogic,Direct.Form.alu,Direct.Form.xor_bits]
  slot_avoid_step (mark _ _ ip202be1 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202be4 rfl unchanged) with [Direct.PrepCert.Form.setByteX,
    Direct.PrepParams.byteWrite]
  slot_avoid_step (mark _ _ ip202be8 rfl unchanged) with [PrepCert.Form.testBytesX,
    PrepParams.low_byte]
  refine AvoidCert.jcc (mark _ _ ip202beb rfl unchanged) 0x202b95 0x202bed
    (by decide) (by decide) (by decide) rfl (.done ?_)
  refine ⟨?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,low_and]
    split
    next h =>
      have ov : SysSeek.overflow x.regs[1] x.regs[2] :=
        of_decide_eq_true ((SysSeek.overflow_test _ _ _).symm.trans h)
      rw [ite_eq_left ov]
      rfl
    next h =>
      have ov : ¬ SysSeek.overflow x.regs[1] x.regs[2] := fun o =>
        h ((SysSeek.overflow_test _ _ _).trans (decide_eq_true o))
      rw [ite_eq_right ov]
      rfl
  intro j hj free
  simp at free
  simp [Ne.symm free.1,Ne.symm free.2]

end Kernel.Proofs.Direct.SlotModel.SysSeek.Body
