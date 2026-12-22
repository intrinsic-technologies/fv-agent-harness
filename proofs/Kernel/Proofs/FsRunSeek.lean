import Kernel.Proofs.FsRunProbe
import Kernel.Proofs.FsRunRows

namespace Kernel.Proofs.Direct.FsRun.Create
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def refs (m : Ram) (i : Nat) := memLoad m (openFileAddr lm i) 32

structure Seek (x : View) (w : Bool) (i : Nat) (y : View) : Prop where
  pc : y.pc = if w then 0x2024d0 else 0x202480
  index : y.regs[14] = bump i
  ptr : y.regs[11] = openFileAddr lm i
  rest : KeepsRegs [11,14,15] x.regs y.regs
  ram : y.ram = x.ram

structure Checked (x : View) (w : Bool) (i : Nat) (y : View) : Prop where
  pc : y.pc = if refs x.ram i = 0 then (if w then 0x2024d8 else 0x202488)
    else (if w then 0x2024f2 else 0x2024a2)
  index : y.regs[14] = bump i
  ptr : y.regs[11] = openFileAddr lm i
  word : y.regs[15] = (refs x.ram i).setWidth 64
  rest : KeepsRegs [11,14,15] x.regs y.regs
  ram : y.ram = x.ram

variable {x y : View} {w : Bool} {i j p : Nat}

theorem file_next (i : Nat) : openFileAddr lm i + 24 = openFileAddr lm (i+1) := by
  change bump (0x211d60+24*i) + bump 24 = bump (0x211d60+24*(i+1))
  rw [bump_add,Nat.mul_succ,Nat.add_assoc]

theorem file_input (hi : i < 128) : Inside Inputs (openFileAddr lm i) 4 := by
  have := file_nat hi
  exact ⟨by omega,by omega,fun b l u => .inl (.inl ⟨by omega,by omega⟩)⟩

theorem busy_test (af : Bool) (v : BitVec 32) (nz : v ≠ 0#32) (yes no : Addr) :
    (if condHolds 4#4 (testSpec af v v) then yes else no) = no := by
  change (if v &&& v == 0 then yes else no) = no
  simp [nz]

theorem check_file (hi : i < 128) (h : Seek x w i y) : Cert 3 y (Checked x w i) := by
  cases w
  · have start : y.pc = 0x202480 := h.pc
    apply Cert.atPc start
    reg_step ip202480 with [RandomRun.load32X,h.ptr]
    · exact file_input hi
    reg_step ip202483 with [PrepMap.test32X,h.ram]
    direct_jcc ip202486 to 0x2024a2 else 0x202488
    apply Cert.done
    refine ⟨test32_branch _ _ _ _,?_,?_,?_,?_,rfl⟩
    · simp [h.index]
    · simp [h.ptr]
    · simp [refs]
    · intro j hj free
      have a : 15 ≠ j := fun eq => free (by simp [eq])
      simpa [a] using h.rest j hj free
  · have start : y.pc = 0x2024d0 := h.pc
    apply Cert.atPc start
    reg_step ip2024d0 with [RandomRun.load32X,h.ptr]
    · exact file_input hi
    reg_step ip2024d3 with [PrepMap.test32X,h.ram]
    direct_jcc ip2024d6 to 0x2024f2 else 0x2024d8
    apply Cert.done
    refine ⟨test32_branch _ _ _ _,?_,?_,?_,?_,rfl⟩
    · simp [h.index]
    · simp [h.ptr]
    · simp [refs]
    · intro j hj free
      have a : 15 ≠ j := fun eq => free (by simp [eq])
      simpa [a] using h.rest j hj free

theorem past_file (hi : i+1 < 128) (h : Checked x w i y) (busy : refs x.ram i ≠ 0) :
    Cert 6 y (Seek x w (i+1)) := by
  cases w
  · have pc : y.pc = 0x2024a2 := h.pc.trans (ite_eq_right busy)
    apply Cert.atPc pc
    reg_step ip2024a2 with [PrepMap.test32X,h.word]
    direct_jcc ip2024a5 to 0x2024be else 0x2024a7
    rw [busy_test _ _ busy]
    reg_step ip2024a7 with [h.index,bump_next]
    reg_step ip2024aa with [Form.add8,h.ptr,file_next]
    reg_step ip2024ae with [bump_next]
    direct_jcc ip2024b5 to 0x202480 else 0x2024b7
    apply Cert.done
    refine ⟨?_,?_,?_,?_,h.ram⟩
    · exact (bump_branch (limit := 128) (i+1) (by omega) (by decide) _ _).trans
        (ite_eq_right (Nat.ne_of_lt hi))
    · simp
    · simp; exact file_next i
    · intro j hj free
      have a : 14 ≠ j := fun eq => free (by simp [eq])
      have b : 11 ≠ j := fun eq => free (by simp [eq])
      simpa [a,b] using h.rest j hj free
  · have pc : y.pc = 0x2024f2 := h.pc.trans (ite_eq_right busy)
    apply Cert.atPc pc
    reg_step ip2024f2 with [PrepMap.test32X,h.word]
    direct_jcc32 ip2024f5 to 0x202423 else 0x2024fb
    rw [busy_test _ _ busy]
    reg_step ip2024fb with [h.index,bump_next]
    reg_step ip2024fe with [Form.add8,h.ptr,file_next]
    reg_step ip202502 with [bump_next]
    direct_jcc ip202509 to 0x2024d0 else 0x20250b
    apply Cert.done
    refine ⟨?_,?_,?_,?_,h.ram⟩
    · exact (bump_branch (limit := 128) (i+1) (by omega) (by decide) _ _).trans
        (ite_eq_right (Nat.ne_of_lt hi))
    · simp
    · simp; exact file_next i
    · intro j hj free
      have a : 14 ≠ j := fun eq => free (by simp [eq])
      have b : 11 ≠ j := fun eq => free (by simp [eq])
      simpa [a,b] using h.rest j hj free

theorem seek_file (pc : x.pc = if w then 0x2024d0 else 0x202480)
    (ptr : x.regs[11] = 0x211d60) (zero : x.regs[14] = 0)
    (hi : j < 128) (busy : ∀ i, i < j → refs x.ram i ≠ 0) :
    Cert (9*j+3) x (Checked x w j) := by
  have scan : Cert (9*j) x (Seek x w j) := by
    refine Cert.iterate (Seek x w) ?_ (i := 0) j (by omega)
      ⟨pc,zero,ptr,KeepsRegs.refl _ _,rfl⟩
    intro i y small h
    exact (check_file (by omega) h).bind (m := 6)
      (fun _ t => past_file (by omega) t (busy i small))
  exact scan.bind (m := 3) (fun _ h => check_file hi h)

theorem boot_seek (pc : x.pc = if w then 0x2024d0 else 0x202480)
    (ptr : x.regs[11] = 0x211d60) (zero : x.regs[14] = 0)
    (hi : j < 128) (rows : Rows p j x.ram) :
    Cert (9*j+3) x (Checked x w j) := by
  refine seek_file pc ptr zero hi ?_
  intro i small
  unfold refs
  rw [rows.refs (by omega),ite_eq_left small]
  decide

end Kernel.Proofs.Direct.FsRun.Create
