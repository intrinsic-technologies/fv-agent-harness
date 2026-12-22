import Kernel.Proofs.SlotStackEntry

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

section Map
variable {s : Fin 16} {va sp ret : Addr} {x y z : View}

theorem UserMap.lookup_select (h : Direct.UserMap.TranslateCaller s va sp ret x) :
    SCert 9 x (Direct.UserMap.Selected s va sp x) := by
  have low : (x.regs[7].setWidth 32).setWidth 64 = bump s.val := by
    rw [h.index,UserImage.slot_cast]
  have baseIn := Direct.UserMap.field_inputs (a := 0x20d020#64) s (by decide) (by decide)
  have sizeIn := UserImage.size_input s
  have data := h.layout.frame (h.save_frame.mono h.data)
  have base : memLoad (memStore x.ram (sp-8#64) x.regs[5])
      (0x20d020#64 + BitVec.ofNat 64 (8*s.val)) 64 = c6iMetalLayout.slotBase s :=
    (data.base s).read
  have size : memLoad (memStore x.ram (sp-8#64) x.regs[5])
      (0x20d0a0#64 + BitVec.ofNat 64 (8*s.val)) 64 = bump (c6iMetalLayout.slotSize s) :=
    (data.size s).read
  have lo := h.lo
  have hi := h.hi
  have sub : (sp-8#64).toNat = sp.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have area : Inside Workspace (sp-8#64) 8 :=
    ⟨by omega,by omega,fun p l u => by unfold Workspace; omega⟩
  apply SCert.atPc h.pc
  s_store UserMap.ip207b90 tame (tame_pc (by decide) mxField_rfl) with [h.rsp]
  · slot_guard [h.rsp]
  · in_stack [h.rsp,sub]
  s_step UserMap.ip207b91 with []
  s_step UserMap.ip207b94 with [h.rsp,h.arg,low,Direct.UserMap.base_address,
    UserImage.size_address,base,size]
  s_read UserMap.ip207b96 with [h.rsp,h.arg,low,Direct.UserMap.base_address,
    UserImage.size_address,base,size]
  · slot_guard [h.rsp,h.arg,low,Direct.UserMap.base_address,UserImage.size_address,base,size]
  s_read UserMap.ip207b9e with [h.rsp,h.arg,low,Direct.UserMap.base_address,
    UserImage.size_address,base,size]
  · slot_guard [h.rsp,h.arg,low,Direct.UserMap.base_address,UserImage.size_address,base,size]
  s_step UserMap.ip207ba6 with []
  s_step UserMap.ip207ba9 with [h.rsp,h.arg,low,Direct.UserMap.base_address,
    UserImage.size_address,base,size]
  s_step UserMap.ip207bad with []
  s_jcc UserMap.ip207bb1 to 0x207c2e else 0x207bb3
  apply SCert.done
  refine ⟨⟨⟨?_,?_,rfl⟩,?_,?_,?_⟩,?_,?_⟩
  · simp
  · intro j hj free
    simp at free
    simp (disch := omega)
  · simp
  · simp
  · simpa using h.arg
  · exact Direct.UserMap.small_branch va
  · simp

end Map

stack_read UserMap.translate_leaf

section Lookup
open scoped Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
variable {m : Ram} {wr : Bool} {i : Fin 16} {s ret dst src len p : Addr} {x y z : View}

theorem UserCopy.Bulk.lookup (pc : x.pc = Direct.UserCopy.Bulk.lookupPC wr)
    (a : Direct.UserCopy.Bulk.Cursors s dst src len x)
    (slot : memLoad x.ram (s+12) 32 = BitVec.ofNat 32 i.val)
    (data : Direct.UserCopy.CallData i s x.ram) (hi : s.toNat + 80 ≤ 0x123fff8) :
    SCert 3 x (Direct.UserCopy.Bulk.Lookup wr i s dst src x) := by
  have stack := SlotModel.UserCopy.CallData.area data
  have input := Direct.UserCopy.Bulk.slot_input data hi
  have ix : x.regs[5]+0xffffffffffffffcc#64 = s+12 := by rw [a.bp]; simp [BitVec.add_assoc]
  have dlo := data.lo
  have dhi := data.hi
  have dsub := data.sub
  apply SCert.atPc pc
  cases wr
  case' false =>
    s_step UserCopy.Bulk.ip2059fa with [ix,a.sp]
    · slot_guard [ix,a.sp]
    s_step UserCopy.Bulk.ip2059fd with []
    s_call UserCopy.Bulk.ip205a00 to 0x207b90 return 0x205a05 with [ix,a.sp]
    · slot_guard [ix,a.sp]
    · first | omega | (simp only [a.sp] at *; omega)
    · first | omega | (simp only [a.sp] at *; omega)
  case' true =>
    s_step UserCopy.Bulk.ip205c2a with [ix,a.sp]
    · slot_guard [ix,a.sp]
    s_step UserCopy.Bulk.ip205c2d with []
    s_call UserCopy.Bulk.ip205c30 to 0x207b90 return 0x205c35 with [ix,a.sp]
    · slot_guard [ix,a.sp]
    · first | omega | (simp only [a.sp] at *; omega)
    · first | omega | (simp only [a.sp] at *; omega)
  all_goals
    apply SCert.done
    refine ⟨data.invoke rfl ?_ ?_ ?_ ?_ (by decide),?_,?_⟩
    · simp [a.srcReg,a.dstReg,Direct.UserCopy.Bulk.vaOf]
    · simpa [ix] using slot
    · simp
    · simp [Direct.UserCopy.Bulk.translatedPC]
    · simp [Direct.UserCopy.Bulk.translatedPC]
    intro j hj keep
    simp at keep
    simp (disch := omega)

end Lookup

stack_read UserCopy.Bulk.translate
stack_read UserCopy.Bulk.test
stack_read UserCopy.Bulk.physical
stack_read UserCopy.Bulk.size

section Copy
open scoped Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
variable {m : Ram} {wr : Bool} {i : Fin 16} {s dst src len p : Addr} {x y z : View}

theorem UserCopy.Bulk.copyCallK (h : Direct.UserCopy.Bulk.Sized wr s dst src len p x y)
    (high : 2^32 ≤ p.toNat) (area : Inside Workspace (s-16) 16)
    (lo : 0x1220000 ≤ (s-8).toNat) (hi : (s-8).toNat + 8 ≤ 0x1240000) :
    SCert 9 y (SlotModel.UserCopy.Bulk.ToCopy wr s dst src len p x) := by
  have stack : Inside Workspace (s-8) 8 := by
    rw [← Direct.UserCopy.Bulk.shift]; exact area.sub 8 8 (by decide)
  have top := HighCopy.high_bits high
  have keep (af : Bool) : condHolds 4#4 (testSpec af (p >>> 32) (p >>> 32)) = false :=
    (Form.test_equal _ _).trans (beq_eq_false_iff_ne.mpr top)
  apply SCert.atPc h.pc
  cases wr
  case' false =>
    s_step UserCopy.Bulk.ip205a25 with []
    s_step UserCopy.Bulk.ip205a28 with [h.pa,h.sp,keep]
    s_step UserCopy.Bulk.ip205a2c with [h.pa,h.sp,keep]
    s_step UserCopy.Bulk.ip205a36 with [h.pa,h.sp,keep]
    s_step UserCopy.Bulk.ip205a3a with [h.pa,h.sp,keep]
    s_step UserCopy.Bulk.ip205a3d with [h.pa,h.sp,keep]
    s_step UserCopy.Bulk.ip205a41 with []
    s_step UserCopy.Bulk.ip205a44 with []
    s_call UserCopy.Bulk.ip205a47 to 0x206e60 return 0x205a4c with [h.pa,h.sp,keep]
    · slot_guard [h.pa,h.sp,keep]
    · simpa [h.sp] using lo
    · simpa [h.sp] using hi
  case' true =>
    s_step UserCopy.Bulk.ip205c55 with []
    s_step UserCopy.Bulk.ip205c58 with [h.pa,h.sp,keep]
    s_step UserCopy.Bulk.ip205c5c with [h.pa,h.sp,keep]
    s_step UserCopy.Bulk.ip205c66 with [h.pa,h.sp,keep]
    s_step UserCopy.Bulk.ip205c6a with [h.pa,h.sp,keep]
    s_step UserCopy.Bulk.ip205c6d with [h.pa,h.sp,keep]
    s_step UserCopy.Bulk.ip205c71 with []
    s_step UserCopy.Bulk.ip205c74 with []
    s_call UserCopy.Bulk.ip205c77 to 0x206e60 return 0x205c7c with [h.pa,h.sp,keep]
    · slot_guard [h.pa,h.sp,keep]
    · simpa [h.sp] using lo
    · simpa [h.sp] using hi
  all_goals
    apply SCert.done
    refine ⟨⟨rfl,?_,?_,?_,?_,area,by decide,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [h.sp] using (Direct.UserCopy.Bulk.shift (s := s)).symm
    · simp [h.dstReg,HighCopy.kva,Direct.UserCopy.Bulk.outArg] <;> exact BitVec.add_comm _ _
    · simp [h.srcReg,HighCopy.kva,Direct.UserCopy.Bulk.inArg] <;> exact BitVec.add_comm _ _
    · simp [h.count,Direct.UserCopy.Bulk.count]
    · rw [Direct.UserCopy.Bulk.shift]; simp [Direct.UserCopy.Bulk.memcpyRet,word64_at]
    · simp [h.mem,Direct.UserCopy.Bulk.memcpyRet]
    · simp [h.bp]
    · simp [h.bx]
    · simp [h.srcReg]
    · simp [h.dstReg]
    · simp [h.pa]
    · simp [h.count,Direct.UserCopy.Bulk.count]

theorem UserCopy.Bulk.prepare (h : SlotModel.UserCopy.Bulk.Head m wr i s dst src len x)
    (ne : len ≠ 0) (pa : Direct.UserMap.translatePA m i (Direct.UserCopy.Bulk.vaOf wr dst src) = p)
    (high : 2^32 ≤ p.toNat) :
    SCert (Direct.UserCopy.Bulk.beforeCopy m i (Direct.UserCopy.Bulk.vaOf wr dst src)) x
      (SlotModel.UserCopy.Bulk.Calling wr s dst src len p x) := by
  have nz : p ≠ 0 := by intro eq; simp [eq] at high
  have dlo := h.data.lo
  have dhi := h.data.hi
  have dsub := h.data.sub
  have d8 : (s-8).toNat + 8 = s.toNat := h.data.sub
  unfold Direct.UserCopy.Bulk.beforeCopy
  refine (UserCopy.Bulk.test h.pc h.toCursors).bind ?_
  intro t r
  have data : Direct.UserCopy.CallData i s t.ram := r.mem.symm ▸ h.data
  have slot : memLoad t.ram (s+12) 32 = BitVec.ofNat 32 i.val := r.mem.symm ▸ h.slot
  have image : Frame (SlotInit.pages i) m t.ram := r.mem.symm ▸ h.image
  refine (UserCopy.Bulk.translate (r.pc.trans (ite_eq_right ne)) r.toCursors slot data h.hi
    image).bind ?_
  intro v a
  refine (UserCopy.Bulk.physical a.pc a.toCursors (a.result.trans pa)).bind ?_
  intro w b
  refine (UserCopy.Bulk.size b nz).bind ?_
  intro y c
  refine (UserCopy.Bulk.copyCallK c high h.area (by omega) (by omega)).weaken ?_
  intro z call
  refine ⟨⟨v,call⟩,SlotModel.UserCopy.Bulk.ToCopy.frame call h.data ?_⟩
  rw [← r.mem]
  exact a.frame

end Copy
end Kernel.Proofs.Direct.SlotModel.StackCopy
