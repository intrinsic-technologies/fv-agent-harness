import Kernel.Proofs.UserAllocRunRangeBody
import Kernel.Proofs.UserMapRunUnmap

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.UserMap (LayoutWords current current_input cr3Addr cr3_input
  cmpMem32Reg cmpMem32Reg_local sub64 sub_value imul32Imm32 imul_value proc_slot32)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip205604 : Site 0x205604 (cmpMem32Reg 0 (.rip 0x7be6)) :=
  ⟨UserMap.cmpMem32Reg_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    cmpMem32Reg_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip207b77 : Site 0x207b77 (cmpMem32Reg 1 (.rip 0x5673)) :=
  ⟨UserMap.cmpMem32Reg_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    cmpMem32Reg_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem checkedSlot (m : Ram) (s : Fin 16) (same other : Addr) :
    (if condHolds 5#4 (cmpSpec (memLoad m 0x20d1f0#64 32) ((bump s.val).setWidth 32))
      then other else same) = if current m s then same else other := by
  have ne (a b : BitVec 32) : condHolds 5#4 (cmpSpec a b) = !(a == b) := neq_branch _ _
  rw [ne]
  change (if !(current m s) then other else same) = _
  cases current m s <;> rfl

structure RangeCall (s : Fin 16) (st ret : Addr) (x : View) : Prop where
  proc : x.regs[7] = Transport.proc KernelLinkMap.pinned s
  layout : LayoutWords x.ram
  room : Room st
  sp : x.regs[4] = st+16#64
  fetch : memLoad x.ram (st+16#64) 64 = ret
  low : ret.toNat < 2^30
  root : current x.ram s → memLoad x.ram (cr3Addr s) 64 = c6iMetalLayout.slotPml4 s

structure RangeExit (s : Fin 16) (st ret : Addr) (x y : View) : Prop where
  pc : y.pc = if current x.ram s then 0x2074ec else ret
  sp : y.regs[4] = if current x.ram s then st+16#64 else st+24#64
  root : current x.ram s → y.regs[7] = c6iMetalLayout.slotPml4 s
  regs : KeepsRegs [0,1,2,4,6,7,8,9,10,11] x.regs y.regs
  mem : RangeMem s st x.ram y.ram

variable {s : Fin 16} {st ret : Addr} {x y : View}

theorem RangeExit.reload (a : RangeExit s st ret x y) (h : RangeCall s st ret x)
    (cur : current x.ram s = true) :
    y.pc = 0x2074ec ∧ y.regs[7] = c6iMetalLayout.slotPml4 s ∧
    Inside Inputs y.regs[4] 8 ∧ memLoad y.ram y.regs[4] 64 = ret ∧ ret.toNat < 2^30 := by
  rw [a.sp,ite_eq_left cur]
  exact ⟨a.pc.trans (ite_eq_left cur),a.root cur,h.room.read.sub 16 8 (by decide),
    (a.mem.fetch h.room).trans h.fetch,h.low⟩

theorem check4K (h : RangeCall s st ret x) (a : Tail4K s st x 0x2055ef y) :
    Cert 7 y (Tail4K s st x (if current x.ram s then 0x20560c else 0x20561a)) := by
  have arg := (a.regs 7 (by decide) (by decide)).trans h.proc
  apply Cert.atPc a.rip
  slot_step ip2055ef with []
  slot_step ip2055f4 with [arg]
  slot_step ip2055f7 with [sub64,sub_value]
  slot_step ip2055fa with []
  slot_step ip2055fe with [imul32Imm32,imul_value,proc_slot32]
  slot_step ip205604 with [cmpMem32Reg]
  · exact current_input
  refine Cert.jcc ip20560a 0x20561a 0x20560c (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  apply Cert.done
  refine ⟨?_,?_,a.bx,a.bp,?_,a.mem⟩
  · simp only [checkedSlot,a.mem.cur h.room]
  · simpa using a.sp
  · intro j hj ne
    have keep := a.regs j hj ne
    simp at ne
    simp (disch := omega) [keep]

theorem check2M (h : RangeCall s st ret x) (a : Tail2M s st x 0x207b77 y) :
    Cert 2 y (Tail2M s st x (if current x.ram s then 0x207b7f else 0x207b8b)) := by
  apply Cert.atPc a.rip
  slot_step ip207b77 with [cmpMem32Reg,a.index]
  · exact current_input
  refine Cert.jcc ip207b7d 0x207b8b 0x207b7f (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  apply Cert.done
  refine ⟨?_,a.sp,a.index,a.regs,a.mem⟩
  simp only [checkedSlot,a.mem.cur h.room]

end Kernel.Proofs.Direct.SlotModel.UserAlloc
