import Kernel.Proofs.UserMapRunEntrySites
import Kernel.Proofs.UserMapRunLayout
import Kernel.Proofs.UserMapRunClear
import Kernel.Proofs.SlotEntry
import Kernel.Proofs.SlotLocate

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5200000

structure UnmapEntry (s : Fin 16) (bp : Addr) (x : View) : Prop where
  pc : x.pc = 0x205620
  sp : x.regs[4] = bp + 8
  proc : x.regs[7] = Transport.proc KernelLinkMap.pinned s
  lo : 0x1220000 ≤ bp.toNat
  hi : bp.toNat + 16 ≤ 0x123fff8
  root : WordAt x.ram (0x20d120#64 + BitVec.ofNat 64 (8*s.val)) (c6iMetalLayout.slotPml4 s)

structure UnmapEntered (s : Fin 16) (bp : Addr) (x y : View) : Prop where
  pc : y.pc = 0x205670
  slot : y.regs[0] = bump s.val
  ptr : y.regs[1] = table s 3
  index : y.regs[2] = 0
  sp : y.regs[4] = bp
  regs : KeepsRegs [0,1,2,4,5,6,8] x.regs y.regs
  saved : y.ram = memStore x.ram bp x.regs[5]

variable {s : Fin 16} {bp : Addr} {x y : View}

theorem UnmapEntry.stack (h : UnmapEntry s bp x) : Inside Workspace bp 16 := by
  have := h.lo
  have := h.hi
  exact ⟨by omega, by omega, fun p l u => by unfold Workspace; omega⟩

theorem UnmapEntry.load (h : UnmapEntry s bp x) :
    memLoad (memStore x.ram bp x.regs[5]) (0x20d120#64 + BitVec.ofNat 64 (8*s.val)) 64 =
      c6iMetalLayout.slotPml4 s := by
  rw [read_past _ _ _ _ _ ?_,h.root.read]
  have := h.lo
  have := h.hi
  unfold Separate
  rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  simp only [BitVec.reduceToNat]
  omega

theorem unmap_entry (h : UnmapEntry s bp x) : Cert 19 x (UnmapEntered s bp x) := by
  have save : x.regs[4]-8#64 = bp := by rw [h.sp]; exact BitVec.add_sub_cancel _ _
  have stack : Inside Workspace bp 8 := by
    simpa using h.stack.sub 0 8 (by decide)
  have input := SlotInit.slot_input s
  have mov := SlotInit.move_low (k := s.val) (by omega)
  have low := SlotInit.high s (p := 3) (by decide)
  simp [table] at low
  apply Cert.atPc h.pc
  unmap_enter [save,h.proc,sub64,sub_value,sar64,sar_value,imul64,imul_value,
    proc_slot64,mov,SlotInit.slot_add,h.load,low,SlotInit.test_z]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp [table]
  · simp
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)
  · rfl

theorem unmap_to_count (h : UnmapEntry s bp x) :
    Cert (19 + 4*32768) x (fun z => ∃ y, UnmapEntered s bp x y ∧ Cleared s y z) :=
  (unmap_entry h).bind fun y e =>
    (clear s e.pc e.ptr e.index).weaken fun _ c => ⟨y,e,c⟩

end Kernel.Proofs.Direct.UserMap
