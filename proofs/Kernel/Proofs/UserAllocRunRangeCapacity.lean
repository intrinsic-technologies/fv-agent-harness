import Kernel.Proofs.UserAllocRunRangeCapacitySites
import Kernel.Proofs.UserAllocRunClip
import Kernel.Proofs.UserAllocRunHugeBytes

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees SlotMap
open Kernel.Proofs.Direct.UserMap (LayoutWords sub64 sub_value sar64 sar_value imul64 imul_value proc_slot64)
open Kernel.Proofs.Direct.UserAlloc (cursor2M huge_extent)
open Kernel.Proofs.Direct.UserAlloc.Unmap (edge)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {x : View} {i stop : Nat}

structure SlotRegs (s : Fin 16) (pc : Addr) (ds : List Nat) (x y : View) : Prop where
  rip : y.pc = pc
  base : y.regs[0] = 0x200000000#64
  index : y.regs[1] = bump s.val
  slot : y.regs[8] = bump s.val
  regs : KeepsRegs ds x.regs y.regs
  ram : y.ram = x.ram

theorem rangeSlot (ip : x.pc = 0x207a70)
    (arg : x.regs[7] = Transport.proc KernelLinkMap.pinned s) :
    Cert 8 x (SlotRegs s 0x207a9a [0,1,8] x) := by
  have mov := SlotInit.move_low (k := s.val) (by omega)
  apply Cert.atPc ip
  slot_step ip207a70 with []
  slot_step ip207a7a with []
  slot_step ip207a7f with [arg]
  slot_step ip207a82 with [sub64,sub_value]
  slot_step ip207a85 with [sar64,sar_value]
  slot_step ip207a89 with []
  slot_step ip207a93 with [imul64,imul_value,proc_slot64]
  slot_step ip207a97 with [Direct.PrepCert.Form.move32X,mov]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl⟩
  · simp
  · simp
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)

theorem rangeLimit (ip : x.pc = 0x207a9a) (base : x.regs[0] = 0x200000000#64)
    (slot : x.regs[8] = bump s.val) (words : LayoutWords x.ram) :
    Cert 11 x (fun y => y.pc = 0x207ad1 ∧ y.regs[9] = edge s ∧
      KeepsRegs [9,10] x.regs y.regs ∧ y.ram = x.ram) := by
  have size : memLoad x.ram (0x20d0a0#64 + BitVec.ofNat 64 (8*s.val)) 64 =
      bump (c6iMetalLayout.slotSize s) := (words.size s).read
  have skip : condHolds 2#4 (cmpSpec (bump (c6iMetalLayout.slotSize s)) 0x4000001#64) = false := by
    have ok := UserImage.slot_nonempty s
    change (!(condHolds 2#4 (cmpSpec (bump (c6iMetalLayout.slotSize s)) 0x4000001#64))) = true at ok
    simpa using ok
  have shl (old : StatusFlags) (of af : Bool) (n : Nat) (v : Addr) :
      (shlSpec old of af n v).1 = v <<< n := rfl
  apply Cert.atPc ip
  slot_step ip207a9a with [slot,UserImage.size_address,size]
  · exact UserImage.size_input s
  slot_step ip207aa2 with [base]
  slot_step ip207aa5 with [size]
  refine Cert.jcc ip207aac 0x207ad1 0x207aae (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  simp only [skip,Bool.false_eq_true,↓reduceIte]
  slot_step ip207aae with []
  slot_step ip207ab5 with []
  slot_step ip207ab9 with []
  slot_step ip207ac0 with []
  slot_step ip207ac6 with []
  slot_step ip207aca with [shl]
  slot_step ip207ace with [base]
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
    have eq := congrArg (fun a : Addr => (a <<< 21) + 0x200000000#64) (UserImage.clamp s)
    simp only [huge_extent] at eq
    exact eq
  · intro j hj ne
    simp at ne
    simp (disch := omega)

structure RangeReady (s : Fin 16) (i stop : Nat) (x y : View) : Prop where
  rip : y.pc = if i = stop then 0x207b77 else 0x207b21
  index : y.regs[1] = bump s.val
  start : y.regs[0] = cursor2M i
  finish : y.regs[6] = cursor2M stop
  ptr : y.regs[2] = table s 35
  regs : KeepsRegs [0,1,2,6,8,9,10] x.regs y.regs
  ram : y.ram = x.ram

theorem rangeReady (le : i ≤ stop) (bound : stop ≤ UserImage.hugePages s)
    (ip : x.pc = 0x207a70) (arg : x.regs[7] = Transport.proc KernelLinkMap.pinned s)
    (words : LayoutWords x.ram) (va : x.regs[6] = cursor2M i)
    (finish : x.regs[2] + x.regs[6] = cursor2M stop) :
    Cert 38 x (RangeReady s i stop x) := by
  refine (rangeSlot ip arg).bind (m := 30) fun y step => ?_
  have lay : LayoutWords y.ram := by rw [step.ram]; exact words
  refine (rangeLimit step.rip step.base step.slot lay).bind (m := 19) ?_
  rintro z ⟨pc,cap,kept,mem⟩
  have reg : KeepsRegs [0,1,8,9,10] x.regs z.regs :=
    (step.regs.mono (by simp)).trans (kept.mono (by simp))
  have len : z.regs[2] + z.regs[6] = cursor2M stop := by
    rw [reg 2 (by decide) (by decide),reg 6 (by decide) (by decide),finish]
  refine (clip2M le bound pc ((reg 6 (by decide) (by decide)).trans va) len
    ((kept 0 (by decide) (by decide)).trans step.base) cap).bind (m := 11) fun t c => ?_
  have layout : LayoutWords t.ram := by rw [c.ram,mem,step.ram]; exact words
  have slot := (c.regs 8 (by decide) (by decide)).trans
    ((kept 8 (by decide) (by decide)).trans step.slot)
  apply (ready2M le (Nat.le_trans bound (UserImage.hugePages_bound s))
    c.rip c.start (c.finish (by decide)) slot layout).weaken
  rintro u ⟨r,ptr⟩
  refine ⟨r.rip,?_,r.start,?_,ptr,?_,?_⟩
  · rw [r.regs 1 (by decide) (by decide),c.regs 1 (by decide) (by decide),
      kept 1 (by decide) (by decide),step.index]
  · exact (r.regs 6 (by decide) (by decide)).trans (c.finish (by decide))
  · exact (reg.mono (by simp)).trans ((c.regs.mono (by simp)).trans (r.regs.mono (by simp)))
  · rw [r.ram,c.ram,mem,step.ram]

end Kernel.Proofs.Direct.SlotModel.UserAlloc
