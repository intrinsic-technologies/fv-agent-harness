import Kernel.Proofs.FsRunSeek
import Kernel.Proofs.FsRunHeader

namespace Kernel.Proofs.Direct.FsRun.Create
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Allocated (x : View) (j p : Nat) (w : Bool) (z : View) : Prop where
  pc : z.pc = if w then 0x202423 else 0x2024be
  index : z.regs[3] = bump j
  rest : KeepsRegs [3,11,14,15] x.regs z.regs
  ram : z.ram = writeEnd x.ram (openFileAddr lm j) p w

variable {x y : View} {w : Bool} {j p q : Nat}

theorem hit (hi : j < 128) (h : Checked x w j y) (free : refs x.ram j = 0)
    (idx : x.regs[9] = bump p)
    (source : if w then x.regs[8] = 0x400000001 else x.regs[2] = 0x300000001) :
    Cert 7 y (Allocated x j p w) := by
  have := file_nat hi
  have area : Inside Workspace (openFileAddr lm j) 24 :=
    ⟨by omega,by omega,fun b l u => .inl ⟨by omega,by omega⟩⟩
  have pipe := (h.rest 9 (by decide) (by decide)).trans idx
  have zero : y.regs[15] = 0 := by rw [h.word,free]; rfl
  cases w
  · have pc : y.pc = 0x202488 := h.pc.trans (ite_eq_left free)
    have value := (h.rest 2 (by decide) (by decide)).trans
      (show x.regs[2] = 0x300000001 from source)
    apply Cert.atPc pc
    reg_step ip202488 with [Form.store64,h.ptr,value,h.ram]
    · simpa using area.sub 0 8 (by decide)
    extra_step ip20248b with [h.ptr,pipe,low32]
    · exact area.sub 8 4 (by decide)
    extra_step ip20248f with [h.ptr]
    · exact area.sub 12 4 (by decide)
    reg_step ip202497 with [Form.storeImm,h.ptr]
    · exact area.sub 16 8 (by decide)
    reg_step ip20249f with [Form.move,h.index]
    reg_step ip2024a2 with [PrepMap.test32X,zero]
    direct_jcc ip2024a5 to 0x2024be else 0x2024a7
    apply Cert.done
    refine ⟨rfl,?_,?_,rfl⟩
    · simp
    · intro k hk freeReg
      have a : 3 ≠ k := fun eq => freeReg (by simp [eq])
      have b : k ∉ [11,14,15] := fun mem => freeReg (List.mem_cons_of_mem _ mem)
      simpa [a] using h.rest k hk b
  · have pc : y.pc = 0x2024d8 := h.pc.trans (ite_eq_left free)
    have value := (h.rest 8 (by decide) (by decide)).trans
      (show x.regs[8] = 0x400000001 from source)
    apply Cert.atPc pc
    reg_step ip2024d8 with [Form.store64,h.ptr,value,h.ram]
    · simpa using area.sub 0 8 (by decide)
    extra_step ip2024db with [h.ptr,pipe,low32]
    · exact area.sub 8 4 (by decide)
    extra_step ip2024df with [h.ptr]
    · exact area.sub 12 4 (by decide)
    reg_step ip2024e7 with [Form.storeImm,h.ptr]
    · exact area.sub 16 8 (by decide)
    reg_step ip2024ef with [Form.move,h.index]
    reg_step ip2024f2 with [PrepMap.test32X,zero]
    direct_jcc32 ip2024f5 to 0x202423 else 0x2024fb
    apply Cert.done
    refine ⟨rfl,?_,?_,rfl⟩
    · simp
    · intro k hk freeReg
      have a : 3 ≠ k := fun eq => freeReg (by simp [eq])
      have b : k ∉ [11,14,15] := fun mem => freeReg (List.mem_cons_of_mem _ mem)
      simpa [a] using h.rest k hk b

theorem boot_allocate (pc : x.pc = if w then 0x2024d0 else 0x202480)
    (ptr : x.regs[11] = 0x211d60) (zero : x.regs[14] = 0)
    (hi : j < 128) (rows : Rows q j x.ram) (idx : x.regs[9] = bump p)
    (source : if w then x.regs[8] = 0x400000001 else x.regs[2] = 0x300000001) :
    Cert (9*j+10) x (Allocated x j p w) := by
  have free : refs x.ram j = 0 := (rows.refs hi).trans (ite_eq_right (Nat.lt_irrefl _))
  exact (boot_seek (w := w) pc ptr zero hi rows).bind (m := 7)
    (fun _ h => hit hi h free idx source)

end Kernel.Proofs.Direct.FsRun.Create
