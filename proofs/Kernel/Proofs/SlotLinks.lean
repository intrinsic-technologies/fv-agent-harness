import Kernel.Proofs.SlotLocate
import Kernel.Proofs.SlotWords

namespace Kernel.Proofs.Direct.SlotInit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

open SlotMap

structure Carry (s : Fin 16) (x : View) (f : Image) (y : View) : Prop where
  stack : y.regs[4] = 0x123ffa0
  keep : preserved x.regs y.regs
  flags : ∃ f : StatusFlags, y.flags = f.store x.flags
  written : Written s x.ram f y.ram

def leafPc (k : Nat) : Addr := if k = 32 then 0x2051db else 0x2051c0
def hugePc (k : Nat) : Addr := if k = 32 then 0x20520c else 0x2051f0

structure Leaf (s : Fin 16) (x : View) (k : Nat) (y : View) extends Carry s x (leaves s k) y where
  pc : y.pc = leafPc k
  dir : y.regs[0] = table s 1
  addr : y.regs[1] = table s 2
  ptr : y.regs[2] = table s (3+k)
  base : y.regs[3] = c6iMetalLayout.slotPml4 s
  index : y.regs[6] = bump k

structure Huge (s : Fin 16) (x : View) (k : Nat) (y : View) extends Carry s x (huge s k) y where
  pc : y.pc = hugePc k
  dir : y.regs[0] = table s 1
  index : y.regs[1] = bump k
  ptr : y.regs[3] = table s (35+k)
  result : k = 32 → y.flags = (cmpSpec 32#64 32#64).store x.flags

variable {k : Nat} {s : Fin 16} {x y : View}

theorem leaf (hk : k < 32) (h : Leaf s x k y) : Cert 7 y (Leaf s x (k+1)) := by
  have pc : y.pc = 0x2051c0 := h.pc.trans (by simp [leafPc,Nat.ne_of_lt hk])
  have safe : Inside Workspace (table s 2 + BitVec.ofNat 64 (8*k)) 8 :=
    cell_valid s (p := 2) (by decide) ⟨k,by omega⟩
  have put := h.written.write 2 (by decide) ⟨k,by omega⟩ (link s (3+k))
  rw [leaf_step s hk] at put
  apply Cert.atPc pc
  slot_leaf [h.ptr,h.addr,h.index,bump_next,scaled,table_next]
  apply Cert.done
  refine ⟨⟨?_,h.keep.trans ?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · simp [h.stack]
  · slot_keeps
  · obtain ⟨_,he⟩ := h.flags
    simp only [he,Form.overwrite]
    exact ⟨_,rfl⟩
  · exact put
  · exact bump_branch (limit := 32) (k+1) hk (by decide) 0x2051c0 0x2051db
  · simp [h.dir]
  · simp [h.addr]
  · simp [Nat.add_assoc]
  · simp [h.base]
  · simp

theorem switch (h : Leaf s x 32 y) : Cert 3 y (Huge s x 0) := by
  have pc : y.pc = 0x2051db := h.pc
  apply Cert.atPc pc
  slot_large [h.base]
  apply Cert.done
  refine ⟨⟨?_,h.keep.trans ?_,?_,?_⟩,rfl,?_,?_,?_,by intro eq; contradiction⟩
  · simp [h.stack]
  · slot_keeps
  · obtain ⟨_,he⟩ := h.flags
    simp only [he,Form.overwrite]
    exact ⟨_,rfl⟩
  · rw [huge_zero]; exact h.written
  · simp [h.dir]
  · simp [Form.xor_self,bump]
  · simp [table]

theorem bias (a : Addr) (k : Nat) :
    a + BitVec.ofNat 64 (8*k) + 64#64 = a + BitVec.ofNat 64 (8*(8+k)) := by
  rw [BitVec.add_assoc,Nat.mul_add,BitVec.ofNat_add,BitVec.add_comm (BitVec.ofNat 64 (8*k))]

theorem large (hk : k < 32) (h : Huge s x k y) : Cert 7 y (Huge s x (k+1)) := by
  have pc : y.pc = 0x2051f0 := h.pc.trans (by simp [hugePc,Nat.ne_of_lt hk])
  have safe : Inside Workspace (table s 1 + BitVec.ofNat 64 (8*(8+k))) 8 :=
    cell_valid s (p := 1) (by decide) ⟨8+k,by omega⟩
  have put := h.written.write 1 (by decide) ⟨8+k,by omega⟩ (link s (35+k))
  rw [huge_step s hk] at put
  obtain ⟨_,he⟩ := h.flags
  apply Cert.atPc pc
  slot_huge [h.ptr,h.dir,h.index,bump_next,scaled,table_next,bias]
  apply Cert.done
  refine ⟨⟨?_,h.keep.trans ?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · simp [h.stack]
  · slot_keeps
  · simp only [he,Form.overwrite]
    exact ⟨_,rfl⟩
  · exact put
  · exact bump_branch (limit := 32) (k+1) hk (by decide) 0x2051f0 0x20520c
  · simp [h.dir]
  · simp
  · simp [Nat.add_assoc]
  · intro eq
    simp [eq,he,Form.overwrite,bump]

theorem links (h : Leaf s x 0 y) : Cert (7*32+ (3+7*32)) y (Huge s x 32) :=
  (Cert.iterate (Leaf s x) (fun lt => leaf lt) 32 rfl h).bind fun _ t =>
    (switch t).bind fun _ u => Cert.iterate (Huge s x) (fun lt => large lt) 32 rfl u

end Kernel.Proofs.Direct.SlotInit
