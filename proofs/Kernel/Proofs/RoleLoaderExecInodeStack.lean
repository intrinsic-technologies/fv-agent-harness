import Kernel.Proofs.RoleLoaderExecInodeRows
import Kernel.Proofs.SlotStackEntry

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.save {i : Fin 16}
    {s src info : Addr} {x : View} (h : Direct.ProcRecovery.Load.Caller i s src info x) :
    SCert 7 x (Direct.UserCopy.Pushed 0x2062b0 (s-40) x) := by
  have low := h.low
  have st := h.stack
  have below : (s-40).toNat = s.toNat-40 := h.below 40 (by decide)
  exact UserCopy.saveAtK Direct.ProcRecovery.Load.pushes (by decide) h.pc
    (by rw [h.sp]; bv_omega)
    (SlotModel.ProcRecovery.Load.Caller.stackArea h 40 56 (by decide) (by decide))
    (by omega) (by have := h.dest; have := h.high; omega)

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.beginRows {i : Fin 16}
    {s src info : Addr} {x y : View} (h : Direct.ProcRecovery.Load.Caller i s src info x)
    (a : Direct.UserCopy.Pushed 0x2062b0 (s-40) x y) :
    SCert 8 y (fun z => Direct.ProcRecovery.Load.Head i s info 0 z ∧
      z.ram = Direct.ProcRecovery.Load.started s src info x) := by
  have bp : y.regs[5] = s := a.bp.trans (BitVec.sub_add_cancel _ _)
  have si := (a.regs 6 (by decide) (by decide)).trans h.source
  have di := (a.regs 7 (by decide) (by decide)).trans h.procArg
  have dx := (a.regs 2 (by decide) (by decide)).trans h.infoArg
  have zero (v : BitVec 32) (ne : v ≠ 0) : condHolds 4#4 (cmpSpec v 0#32) = false :=
    (Direct.PrepParams.cmp_je _ _).trans (beq_eq_false_iff_ne.mpr ne)
  have nz := zero _ (h.savedCount a)
  have spill : s+0xffffffffffffffc8#64 = s-56 := by bv_omega
  have dest : s+0xffffffffffffffb8#64 = s-72 := by bv_omega
  have low := h.low
  have b56 : (s-56).toNat = s.toNat-56 := h.below 56 (by decide)
  have b72 : (s-72).toNat = s.toNat-72 := h.below 72 (by decide)
  have st := h.stack
  have dst := h.dest
  have hgh := h.high
  apply SCert.atPc (show y.pc = 0x2062bd from a.pc)
  s_step ProcRecovery.Load.ip2062bd with [a.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  s_store ProcRecovery.Load.ip2062c1 tame (tame_pc (by decide) mxField_rfl) with [bp,si,spill]
  · exact SlotModel.ProcRecovery.Load.Caller.stackArea h 56 8 (by decide) (by decide)
  · in_stack [bp,spill,b56]
  s_step ProcRecovery.Load.ip2062c5 with [Direct.ProcessRun.cmpDword,bp,si,dx]
  all_goals try exact (SlotModel.ProcRecovery.Load.Caller.header h).sub 16 4 (by decide)
  s_jcc32 ProcRecovery.Load.ip2062c9 to 0x206506 else 0x2062cf
  refine SCert.atPc (pc := 0x2062cf) ?_ ?_
  · apply ite_eq_right
    exact Bool.eq_false_iff.mp nz
  s_step ProcRecovery.Load.ip2062cf with []
  s_step ProcRecovery.Load.ip2062d2 with []
  s_store ProcRecovery.Load.ip2062d4 tame (tame_pc (by decide) mxField_rfl) with [bp,dx,dest]
  · exact SlotModel.ProcRecovery.Load.Caller.stackArea h 72 8 (by decide) (by decide)
  · in_stack [bp,dest,b72]
  s_step ProcRecovery.Load.ip2062d8 with []
  apply SCert.done
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,?_⟩
  · simp [BitVec.sub_eq_add_neg]
  · simpa using bp
  · simpa using di
  · rfl
  · simp [bump]
  · simpa using dx
  · simp [Direct.ProcRecovery.Load.started,a.mem]

section Fields
open Kernel.Proofs.Direct.ProcRecovery.Load (MapAt firstPage segmentMem segmentReads rowAddress
  fileMem offsetMem indexMem)
open Kernel.Proofs.Direct.ProcRecovery (phAt)
open Kernel.Proofs.KernelObjects.ElfLoader

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.fields {i : Fin 16}
    {s src info : Addr} {x y z : View} {j : Nat} (h : Direct.ProcRecovery.Load.Caller i s src info x)
    (a : Direct.ProcRecovery.Load.Selected i s info j y z) (hi : j < 16) (load : phType y.ram (phAt j) = 1) :
    SCert 12 z (fun u =>
      MapAt i s 0x206333 (firstPage y.ram j) (Direct.ProcRecovery.Check.endVal y.ram (phAt j)) u ∧
      u.ram = segmentMem s j y.ram) := by
  have pc : z.pc = 0x2062f5 := by rw [a.pc,ite_eq_left load]
  have b80 : s+0xffffffffffffffb0#64 = s-80 := by bv_omega
  have b88 : s+0xffffffffffffffa8#64 = s-88 := by bv_omega
  have b96 : s+0xffffffffffffffa0#64 = s-96 := by bv_omega
  have b104 : s+0xffffffffffffff98#64 = s-104 := by bv_omega
  have b112 : s+0xffffffffffffff90#64 = s-112 := by bv_omega
  have o : bump (56*j)+0x6295c8#64 = phAt j+8#64 := rowAddress j 8
  have v : bump (56*j)+0x6295d0#64 = phAt j+16#64 := rowAddress j 16
  have f : bump (56*j)+0x6295e0#64 = phAt j+32#64 := rowAddress j 32
  have l : bump (56*j)+0x6295e8#64 = phAt j+40#64 := rowAddress j 40
  have low := h.low
  have st := h.stack
  have dst := h.dest
  have hgh := h.high
  have c80 : (s-80).toNat = s.toNat-80 := h.below 80 (by decide)
  have c88 : (s-88).toNat = s.toNat-88 := h.below 88 (by decide)
  have c96 : (s-96).toNat = s.toNat-96 := h.below 96 (by decide)
  have c104 : (s-104).toNat = s.toNat-104 := h.below 104 (by decide)
  have c112 : (s-112).toNat = s.toNat-112 := h.below 112 (by decide)
  obtain ⟨off,va,file,len⟩ := segmentReads h y.ram hi
  simp [fileMem,offsetMem,indexMem] at off va file len
  apply SCert.atPc pc
  s_store ProcRecovery.Load.ip2062f5 tame (tame_pc (by decide) mxField_rfl)
    with [a.bp,b80,a.index,a.mem]
  · exact SlotModel.ProcRecovery.Load.Caller.stackArea h 80 8 (by decide) (by decide)
  · in_stack [a.bp,b80,c80]
  s_step ProcRecovery.Load.ip2062f9 with [a.offset,o,off]
  all_goals try exact (SlotModel.ProcRecovery.Load.rowArea hi).sub 8 8 (by decide)
  s_store ProcRecovery.Load.ip206300 tame (tame_pc (by decide) mxField_rfl) with [a.bp,b88]
  · exact SlotModel.ProcRecovery.Load.Caller.stackArea h 88 8 (by decide) (by decide)
  · in_stack [a.bp,b88,c88]
  s_step ProcRecovery.Load.ip206304 with [a.offset,v,va]
  all_goals try exact (SlotModel.ProcRecovery.Load.rowArea hi).sub 16 8 (by decide)
  s_step ProcRecovery.Load.ip20630b with [a.offset,f,file]
  all_goals try exact (SlotModel.ProcRecovery.Load.rowArea hi).sub 32 8 (by decide)
  s_store ProcRecovery.Load.ip206312 tame (tame_pc (by decide) mxField_rfl) with [a.bp,b96]
  · exact SlotModel.ProcRecovery.Load.Caller.stackArea h 96 8 (by decide) (by decide)
  · in_stack [a.bp,b96,c96]
  s_step ProcRecovery.Load.ip206316 with [a.offset,l,len]
  all_goals try exact (SlotModel.ProcRecovery.Load.rowArea hi).sub 40 8 (by decide)
  s_step ProcRecovery.Load.ip20631d with []
  s_step ProcRecovery.Load.ip206320 with [Direct.UserAlloc.and64Imm32,Direct.UserAlloc.and_value]
  s_store ProcRecovery.Load.ip206327 tame (tame_pc (by decide) mxField_rfl) with [a.bp,b104]
  · exact SlotModel.ProcRecovery.Load.Caller.stackArea h 104 8 (by decide) (by decide)
  · in_stack [a.bp,b104,c104]
  s_store ProcRecovery.Load.ip20632b tame (tame_pc (by decide) mxField_rfl) with [a.bp,b112]
  · exact SlotModel.ProcRecovery.Load.Caller.stackArea h 112 8 (by decide) (by decide)
  · in_stack [a.bp,b112,c112]
  s_step ProcRecovery.Load.ip20632f with [Direct.Form.lea]
  apply SCert.done
  refine ⟨⟨⟨?_,?_,?_⟩,rfl,?_,?_⟩,?_⟩
  · simpa using a.sp
  · simpa using a.bp
  · simpa using a.proc
  · simp [firstPage]
  · simp [Direct.ProcRecovery.Check.endVal]
  · rfl

end Fields

section Calls
open Kernel.Proofs.Direct.ProcRecovery.Load (MapAt MapCall Page Space pushed LookupCall CopyHead
  errorMem statusMem statusFrame Bottom)

theorem callSlot_lo {i : Fin 16} {s src info : Addr} {x : View}
    (h : Direct.ProcRecovery.Load.Caller i s src info x) :
    0x1220000 ≤ (s-120).toNat ∧ (s-120).toNat + 8 ≤ 0x1240000 := by
  have e : (s-120).toNat = s.toNat-120 := h.below 120 (by decide)
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  omega

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.mapCall {i : Fin 16}
    {s src info page stop : Addr} {x y : View} (h : Direct.ProcRecovery.Load.Caller i s src info x)
    (a : MapAt i s 0x206340 page stop y) (p : Page page stop) (space : Space i y.ram) :
    SCert 3 y (MapCall i s page stop y) := by
  have saved := a.toBase.returnSlot
  have e : (s-120).toNat = s.toNat-120 := h.below 120 (by decide)
  have slot := callSlot_lo h
  have l := h.low
  have := h.stack
  have := h.dest
  have := h.high
  have after := space.pushed h 0x20634b
  apply SCert.atPc a.ip
  s_step ProcRecovery.Load.ip206340 with []
  s_step ProcRecovery.Load.ip206343 with []
  s_call ProcRecovery.Load.ip206346 to 0x2053e0 return 0x20634b with [saved]
  all_goals try (first
    | (rw [saved]; exact SlotModel.ProcRecovery.Load.Caller.stackArea h 120 8 (by decide) (by decide))
    | exact SlotModel.ProcRecovery.Load.Caller.stackArea h 120 8 (by decide) (by decide)
    | (rw [saved]; omega)
    | omega)
  apply SCert.done
  refine ⟨⟨⟨⟨?_,?_,by omega,by omega,?_,by decide,?_,?_⟩,rfl,?_,by omega,?_⟩,
    p.small,p.aligned⟩,?_,?_,?_,?_,?_⟩
  · simpa using a.addr
  · simp
  · simp [Direct.word64_at]
  · simpa [pushed,saved] using after.layout
  · simpa [pushed,saved] using after.tree
  · simpa using a.proc
  · simpa [pushed,saved] using after.backed
  · simpa using a.bp
  · simpa using a.proc
  · simpa using a.addr
  · simpa using a.last
  · simp [pushed]

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.copyStart {i : Fin 16}
    {s src info : Addr} {x y : View} (h : Direct.ProcRecovery.Load.Caller i s src info x)
    (a : Direct.ProcRecovery.Load.Base i s y) (pc : y.pc = 0x206360) :
    SCert 3 y (fun z => CopyHead i s 0 z ∧ z.ram = errorMem s y.ram) := by
  have addr : s+0xffffffffffffffd0#64 = s-48 := by bv_omega
  have low := h.low
  have st := h.stack
  have dst := h.dest
  have hgh := h.high
  have b48 : (s-48).toNat = s.toNat-48 := h.below 48 (by decide)
  apply SCert.atPc pc
  s_store ProcRecovery.Load.ip206360 tame (tame_pc (by decide) mxField_rfl) with [a.bp,addr]
  · exact SlotModel.ProcRecovery.Load.Caller.stackArea h 48 8 (by decide) (by decide)
  · in_stack [a.bp,addr,b48]
  s_step ProcRecovery.Load.ip206368 with [Direct.PrepCert.Form.xor32X,a.bp,addr]
  s_jump ProcRecovery.Load.ip20636b to 0x2063a6
  apply SCert.done
  refine ⟨⟨⟨⟨?_,?_,?_⟩,?_⟩,rfl⟩,?_⟩
  · simpa using a.sp
  · simpa using a.bp
  · simpa using a.proc
  · simp
  · rfl

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.callLookup {i : Fin 16}
    {s src info done len va : Addr} {x y z : View}
    (h : Direct.ProcRecovery.Load.Caller i s src info x) (a : Direct.ProcRecovery.Load.Checked i s done len y z)
    (more : done.toNat < len.toNat) (read : memLoad y.ram (s-104#64) 64 = va)
    (space : Space i y.ram) : SCert 5 z (LookupCall i s done len va y) := by
  have pc : z.pc = 0x2063b3 := by rw [a.pc,ite_eq_right (Nat.not_le.mpr more)]
  have addr : s+0xffffffffffffff98#64 = s-104 := by bv_omega
  have saved := a.toBase.returnSlot
  have e : (s-120).toNat = s.toNat-120 := h.below 120 (by decide)
  have slot := callSlot_lo h
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  have after := space.pushed h 0x2063c6
  apply SCert.atPc pc
  s_step ProcRecovery.Load.ip2063b3 with [a.bp,addr,a.mem,read]
  all_goals try exact Direct.ProcRecovery.Load.Caller.stackInput h 104 (by decide)
  s_step ProcRecovery.Load.ip2063b7 with [a.progress]
  s_step ProcRecovery.Load.ip2063bb with []
  s_step ProcRecovery.Load.ip2063be with []
  s_call ProcRecovery.Load.ip2063c1 to 0x2056b0 return 0x2063c6 with [saved]
  all_goals try (first
    | (rw [saved]; exact SlotModel.ProcRecovery.Load.Caller.stackArea h 120 8 (by decide) (by decide))
    | exact SlotModel.ProcRecovery.Load.Caller.stackArea h 120 8 (by decide) (by decide)
    | (rw [saved]; omega)
    | omega)
  apply SCert.done
  refine ⟨⟨⟨?_,?_,by omega,by omega,?_,by decide,?_,?_⟩,rfl,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp [Direct.word64_at]
  · simpa [pushed,saved] using after.layout
  · simpa [pushed,saved] using after.tree
  · simpa using a.proc
  · simpa using a.bp
  · simpa using a.proc
  · simp
  · simpa using a.left
  · simpa using a.progress
  · simp [pushed]

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.status {i : Fin 16}
    {s src info : Addr} {x y : View} {j : Nat} (h : Direct.ProcRecovery.Load.Caller i s src info x)
    (a : Direct.ProcRecovery.Load.Base i s y) (pc : y.pc = 0x2064c3)
    (ptr : memLoad y.ram (s-72) 64 = info) (index : memLoad y.ram (s-80) 64 = bump j) :
    SCert 12 y (fun z => Bottom i s info j z ∧
      Frame (fun p => ¬ Direct.ProcRecovery.Load.statusWords s p) y.ram z.ram) := by
  have l : s+0xffffffffffffffd0#64 = s-48 := by bv_omega
  have r : s+0xffffffffffffffc0#64 = s-64 := by bv_omega
  have p : s+0xffffffffffffffb8#64 = s-72 := by bv_omega
  have q : s+0xffffffffffffffb0#64 = s-80 := by bv_omega
  have low := h.low
  have st := h.stack
  have dst := h.dest
  have hgh := h.high
  have b48 : (s-48).toNat = s.toNat-48 := h.below 48 (by decide)
  have b64 : (s-64).toNat = s.toNat-64 := h.below 64 (by decide)
  have loadInfo (v : Addr) : memLoad (statusMem s y.ram v) (s-72#64) 64 = info :=
    ((statusFrame h _ v).load (n := 64)
      (Direct.ProcRecovery.Load.Caller.statusArea h 72 (by decide) (by decide))).trans ptr
  have loadIndex (v : Addr) : memLoad (statusMem s y.ram v) (s-80#64) 64 = bump j :=
    ((statusFrame h _ v).load (n := 64)
      (Direct.ProcRecovery.Load.Caller.statusArea h 80 (by decide) (by decide))).trans index
  unfold statusMem at loadInfo loadIndex
  have clear (af : Bool) : condHolds 5#4 (testSpec af 0#64 0#64) = false := by rfl
  apply SCert.atPc pc
  s_step ProcRecovery.Load.ip2064c3 with []
  s_store ProcRecovery.Load.ip2064c5 tame (tame_pc (by decide) mxField_rfl)
    with [a.bp,l,Direct.Form.xor_self]
  · exact SlotModel.ProcRecovery.Load.Caller.stackArea h 48 8 (by decide) (by decide)
  · in_stack [a.bp,l,b48]
  s_jump ProcRecovery.Load.ip2064c9 to 0x2064d3
  s_step ProcRecovery.Load.ip2064d3 with []
  s_step ProcRecovery.Load.ip2064d5 with [a.bp,l,Direct.word64_at,Direct.Form.xor_self]
  all_goals try exact Direct.ProcRecovery.Load.Caller.stackInput h 48 (by decide)
  s_step ProcRecovery.Load.ip2064d9 with [Direct.Form.test64]
  s_step ProcRecovery.Load.ip2064dc
    with [Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite,clear]
  s_step ProcRecovery.Load.ip2064df with [a.bp,r]
  all_goals try exact Direct.ProcRecovery.Load.Caller.stackInput h 64 (by decide)
  s_step ProcRecovery.Load.ip2064e3 with [clear]
  s_store ProcRecovery.Load.ip2064e7 tame (tame_pc (by decide) mxField_rfl) with [a.bp,r]
  · exact SlotModel.ProcRecovery.Load.Caller.stackArea h 64 8 (by decide) (by decide)
  · in_stack [a.bp,r,b64]
  s_step ProcRecovery.Load.ip2064eb with [a.bp,p,loadInfo]
  all_goals try exact Direct.ProcRecovery.Load.Caller.stackInput h 72 (by decide)
  s_step ProcRecovery.Load.ip2064ef with [a.bp,q,loadIndex]
  all_goals try exact Direct.ProcRecovery.Load.Caller.stackInput h 80 (by decide)
  apply SCert.done
  refine ⟨⟨⟨?_,?_,?_⟩,rfl,?_,?_,?_⟩,?_⟩
  · simpa using a.sp
  · simpa using a.bp
  · simpa using a.proc
  · simp [KernelObjects.ElfLoader.setWidth8_mergeGPR8,setccSpec]
  · simp
    exact loadInfo _
  · simp
    exact loadIndex _
  · exact statusFrame h _ _

end Calls

stack_read ProcRecovery.Load.enter
end Kernel.Proofs.Direct.SlotModel.StackCopy
