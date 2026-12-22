import Kernel.Proofs.SlotStackEntry
import Kernel.Proofs.RandomRunSlotCore

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.RandomRun (BlockKey BlockCopy localStore atDisp shiftTwo OutputLoop
  addLoad32 outputNumber feedStable)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

local macro "stk " "[" facts:term,* "]" : tactic => `(tactic|
  first | exact InStack.nil | in_stack [$facts,*])

section
variable {x y : View} {i : Nat}

theorem Local.Kernel.Proofs.Direct.SlotModel.RandomRun.blockConstants (pc : x.pc = 0x2068d4)
    (sp : x.regs[4] = 0x123fdc0) (bp : x.regs[5] = 0x123fe90) (ptr : x.regs[6] = 0x123fea0) :
    SCert 6 x (BlockKey x 0) := by
  apply SCert.atPc pc
  s_step SlotModel.RandomRun.ip2068d4 with [bp]
  s_store SlotModel.RandomRun.ip2068de
    tame (tame_auto SlotModel.RandomRun.ip2068de bool_true_rfl mxField_rfl) with [bp]
  · slot_guard [bp]
  · stk [bp]
  s_step SlotModel.RandomRun.ip2068e5 with [bp]
  s_store SlotModel.RandomRun.ip2068ef
    tame (tame_auto SlotModel.RandomRun.ip2068ef bool_true_rfl mxField_rfl) with [bp]
  · slot_guard [bp]
  · stk [bp]
  s_step SlotModel.RandomRun.ip2068f6 with []
  s_step SlotModel.RandomRun.ip2068fb with []
  apply SCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [bump]
  · simp [sp]
  · simp [bp]
  · simp [ptr]
  · exact localStore (localStore (Frame.refl _) (by decide) (by decide)) (by decide) (by decide)

theorem Local.Kernel.Proofs.Direct.SlotModel.RandomRun.blockCounter (h : BlockKey x 8 y) :
    SCert 7 y (BlockCopy x 0) := by
  have pc : y.pc = 0x206917 := h.ip
  apply SCert.atPc pc
  s_store SlotModel.RandomRun.ip206917
    tame (tame_auto SlotModel.RandomRun.ip206917 bool_true_rfl mxField_rfl) with [h.bp,h.ptr]
  · slot_guard [h.bp]
  · stk [h.bp]
  s_store SlotModel.RandomRun.ip20691e
    tame (tame_auto SlotModel.RandomRun.ip20691e bool_true_rfl mxField_rfl) with [h.bp,h.ptr]
  · slot_guard [h.bp]
  · stk [h.bp]
  s_step SlotModel.RandomRun.ip206924 with [h.bp,h.ptr]
  s_store SlotModel.RandomRun.ip206928
    tame (tame_auto SlotModel.RandomRun.ip206928 bool_true_rfl mxField_rfl) with [h.bp,h.ptr]
  · slot_guard [h.bp]
  · stk [h.bp]
  s_store SlotModel.RandomRun.ip20692e
    tame (tame_auto SlotModel.RandomRun.ip20692e bool_true_rfl mxField_rfl) with [h.bp,h.ptr]
  · slot_guard [h.bp]
  · stk [h.bp]
  s_step SlotModel.RandomRun.ip206939 with []
  s_step SlotModel.RandomRun.ip20693b with []
  apply SCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_⟩,?_⟩
  · simp [h.sp]
  · simp [h.bp]
  · direct_readback [h.bp,h.ptr]
  · repeat' first
      | exact h.frame
      | refine localStore ?_ (by decide) (by decide)
  · simp [bump]

theorem Local.Kernel.Proofs.Direct.SlotModel.RandomRun.blockKeyWord (hi : i < 8) (h : BlockKey x i y) :
    SCert 5 y (BlockKey x (i+1)) := by
  have pc : y.pc = 0x206900 := h.ip.trans (ite_eq_right (by omega))
  have src : Inside Inputs (bump (16+4*i) + 0x629930) 4 := by
    rw [BitVec.add_comm]
    slot_guard [bump]
  have addr : (0x123fe90 : Addr) + bump (16+4*i) + 0xffffffffffffff30#64 =
      0x123fdc0 + bump (16+4*i) := atDisp _ _ _
  have dst : Inside Workspace (0x123fdc0 + bump (16+4*i)) 4 := by slot_guard [bump]
  have num : (0x123fdc0 + bump (16+4*i)).toNat = 0x123fdc0 + (16+4*i) :=
    addr_sum 0x123fdc0 (16+4*i) (by simp; omega)
  have inc : (addSpec (bump (16+4*i)) 4#64).1 = bump (16+4*(i+1)) := by
    change bump (16+4*i) + bump 4 = _
    rw [bump_add,Nat.mul_succ,Nat.add_assoc]
  have inc2 : bump (16+4*i) + 4#64 = bump (16+4*(i+1)) := inc
  have back := bump_branch (limit := 48) (16+4*(i+1)) (by omega) (by decide)
    0x206900 0x206917
  simp only [show 16 + 4 * (i+1) = 48 ↔ i+1 = 8 by omega] at back
  apply SCert.atPc pc
  s_step SlotModel.RandomRun.ip206900 with []
  · rw [h.index]; exact src
  s_store SlotModel.RandomRun.ip206906
    tame (tame_auto SlotModel.RandomRun.ip206906 bool_true_rfl mxField_rfl) with []
  · rw [h.index,h.bp,addr]; exact dst
  · rw [h.index,h.bp,addr]
    exact InStack.store (by rw [num]; omega) (by rw [num]; omega)
  s_step SlotModel.RandomRun.ip20690d with []
  s_step SlotModel.RandomRun.ip206911 with []
  s_jcc SlotModel.RandomRun.ip206915 to 0x206900 else 0x206917
  apply SCert.done
  rw [h.index,h.bp,addr]
  simp only [inc2]
  refine ⟨back,?_,?_,?_,?_,localStore h.frame (by omega) (by omega)⟩
  · simp
  · simp [h.sp]
  · simp [h.bp]
  · simp [h.ptr]

theorem Local.Kernel.Proofs.Direct.SlotModel.RandomRun.blockCopyWord (hi : i < 16)
    (h : BlockCopy x i y) : SCert 5 y (BlockCopy x (i+1)) := by
  have pc : y.pc = 0x206940 := h.ip.trans (ite_eq_right (by omega))
  have load : (0x123fe90 : Addr) + bump (4*i) + 0xffffffffffffff30#64 =
      0x123fdc0 + bump (4*i) := atDisp _ _ _
  have store : (0x123fe90 : Addr) + bump (4*i) + 0xffffffffffffff80#64 =
      0x123fe10 + bump (4*i) := atDisp _ _ _
  have src : Inside Inputs (0x123fdc0 + bump (4*i)) 4 := by slot_guard [bump]
  have dst : Inside Workspace (0x123fe10 + bump (4*i)) 4 := by slot_guard [bump]
  have num : (0x123fe10 + bump (4*i)).toNat = 0x123fe10 + 4*i :=
    addr_sum 0x123fe10 (4*i) (by simp; omega)
  apply SCert.atPc pc
  s_step SlotModel.RandomRun.ip206940 with []
  · rw [h.index,h.bp,shiftTwo,load]; exact src
  s_store SlotModel.RandomRun.ip206947
    tame (tame_auto SlotModel.RandomRun.ip206947 bool_true_rfl mxField_rfl) with []
  · rw [h.index,h.bp,shiftTwo,store]; exact dst
  · rw [h.index,h.bp,shiftTwo,store]
    exact InStack.store (by rw [num]; omega) (by rw [num]; omega)
  s_step SlotModel.RandomRun.ip20694b with [h.index,bump_next]
  s_step SlotModel.RandomRun.ip20694e with []
  s_jcc SlotModel.RandomRun.ip206952 to 0x206940 else 0x206954
  apply SCert.done
  simp only [h.bp,shiftTwo,load,store]
  refine ⟨⟨?_,?_,?_,?_,localStore h.frame (by omega) (by omega)⟩,?_⟩
  · exact bump_branch (limit := 16) (i+1) hi (by decide) 0x206940 0x206954
  · simp [h.sp]
  · simp [h.bp]
  · rw [read_past _ _ _ _ _ ?_,h.ptr]
    unfold Separate
    simp only [num,show (0x123fe00 : Addr).toNat = 0x123fe00 by rfl]
    omega
  · simp

theorem Local.Kernel.Proofs.Direct.SlotModel.RandomRun.outputWord (hi : i < 16)
    (h : OutputLoop x i y) : SCert 6 y (OutputLoop x (i+1)) := by
  have pc : y.pc = 0x206b90 := h.pc.trans (ite_eq_right (by omega))
  have a : (0x123fe90 : Addr) + bump (4*i) + 0xffffffffffffff30#64 =
      0x123fdc0 + bump (4*i) := atDisp _ _ _
  have b : (0x123fe90 : Addr) + bump (4*i) + 0xffffffffffffff80#64 =
      0x123fe10 + bump (4*i) := atDisp _ _ _
  have first : Inside Inputs (0x123fdc0 + bump (4*i)) 4 := by slot_guard [bump]
  have second : Inside Inputs (0x123fe10 + bump (4*i)) 4 := by slot_guard [bump]
  have dst : Inside Workspace (0x123fea0 + bump (4*i)) 4 := by slot_guard [bump]
  have num := outputNumber hi
  apply SCert.atPc pc
  s_step SlotModel.RandomRun.ip206b90 with []
  · rw [h.index,h.bp,shiftTwo,a]; exact first
  s_step SlotModel.RandomRun.ip206b97 with [addLoad32]
  · rw [h.index,h.bp,shiftTwo,b]; exact second
  s_store SlotModel.RandomRun.ip206b9b
    tame (tame_auto SlotModel.RandomRun.ip206b9b bool_true_rfl mxField_rfl) with []
  · rw [h.dest,h.index,shiftTwo]; exact dst
  · rw [h.dest,h.index,shiftTwo]
    exact InStack.store (by omega) (by omega)
  s_step SlotModel.RandomRun.ip206b9e with [h.index,bump_next]
  s_step SlotModel.RandomRun.ip206ba1 with []
  s_jcc SlotModel.RandomRun.ip206ba5 to 0x206b90 else 0x206ba7
  apply SCert.done
  simp only [h.bp,h.dest,shiftTwo,a,b]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact bump_branch (limit := 16) (i+1) hi (by decide) 0x206b90 0x206ba7
  · simp
  · simp [h.dest]
  · simp [h.sp]
  · simp [h.bp]
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · rw [read_back _ _ _ (by decide) (by decide)]
      exact feedStable h.frame hi
    · have prev := outputNumber (Nat.lt_trans lt hi)
      rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
      exact h.words j lt
  · refine Frame.afterWrite _ _ _ h.frame (by omega) ?_
    intro p hp lo up
    exact hp (by unfold Window; omega)

end
end Kernel.Proofs.Direct.SlotModel.StackCopy
