import Kernel.Proofs.RoleLoaderExecInodeStack
import Kernel.Proofs.SlotStackLoop

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem UserMap.va_wrapper {s : Fin 16} {va sp ret : Addr} {x : View}
    (h : Direct.UserMap.VaCaller s va sp ret x) :
    SCert 8 x (Direct.UserMap.Wrapped s va sp ret x) := by
  have st := SlotModel.UserMap.Lookup.stack h.toLookup
  have inp : Inside Inputs (sp-8#64) 8 := st.mono fun _ => Workspace.input
  have sv := h.save
  have lo := h.lo
  have hi := h.hi
  apply SCert.atPc h.pc
  s_store UserMap.ip2056b0 tame (tame_pc (by decide) mxField_rfl) with [h.rsp]
  · first | exact st | (rw [h.rsp]; exact st)
  · in_stack [h.rsp,sv]
  s_step UserMap.ip2056b1 with []
  s_step UserMap.ip2056b4 with []
  s_step UserMap.ip2056b9 with [h.rsp,h.proc,Direct.UserMap.sub64,Direct.UserMap.sub_value]
  s_step UserMap.ip2056bc with [h.rsp]
  s_step UserMap.ip2056c0
    with [Direct.UserMap.imul32Imm32,Direct.UserMap.imul_value,Direct.UserMap.proc_slot32]
  s_step UserMap.ip2056c6 with []
  all_goals try exact inp
  s_jump UserMap.ip2056c7 to 0x207b90
  apply SCert.done
  refine ⟨⟨h.afterSave ?_ ?_ h.save_frame,rfl,?_⟩,?_,h.save_frame⟩
  · simpa using h.arg
  · simp [BitVec.sub_add_cancel]
  · simp [bump]
  · intro j hj free
    simp at free
    by_cases rbp : j = 5
    · subst j; simp
    by_cases rsp : j = 4
    · subst j; simp [h.rsp,BitVec.sub_add_cancel]
    simp (disch := omega)

section Calls
open Kernel.Proofs.Direct.ProcRecovery.Load (pushed physical)

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.inodeCall {i : Fin 16}
    {s src info done d start count : Addr} {n : Nat} {x y z : View}
    (h : Direct.ProcRecovery.Load.Caller i s src info x)
    (a : Direct.ProcRecovery.Load.Fragment i s done d start count 0x20643c y z)
    (source : memLoad y.ram (s-56) 64 = src)
    (ino : memLoad y.ram (src+4) 32 = BitVec.ofNat 32 n) :
    SCert 4 z (Direct.ProcRecovery.Load.InodeCall i s done d start count n z) := by
  have spill : s+0xffffffffffffffc8#64 = s-56 := by bv_omega
  have saved : memLoad z.ram (s-56#64) 64 = src :=
    (a.frame.load (n := 64) (Direct.ProcRecovery.Load.Caller.offLookup h 56 (by decide))).trans source
  have desc : Inside (Window src.toNat 24) src 24 :=
    ⟨h.srcRange.1,h.srcRange.2.1,fun _ l u => ⟨l,u⟩⟩
  have inoZ : memLoad z.ram (src+4#64) 32 = BitVec.ofNat 32 n :=
    ((Direct.ProcRecovery.Load.Caller.srcFrame h a.frame).load (n := 32)
      (desc.sub 4 4 (by decide))).trans ino
  have ret := a.toBase.returnSlot
  have e : (s-120).toNat = s.toNat-120 := h.below 120 (by decide)
  have slot := callSlot_lo h
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  apply SCert.atPc a.ip
  s_step ProcRecovery.Load.ip20643c with [a.bp,spill,saved]
  all_goals try exact Direct.ProcRecovery.Load.Caller.stackInput h 56 (by decide)
  s_step ProcRecovery.Load.ip206440 with [Direct.Form.load32,inoZ]
  all_goals try exact h.srcRange.sub 4 4 (by decide)
  s_step ProcRecovery.Load.ip206443 with []
  s_call ProcRecovery.Load.ip206446 to 0x203380 return 0x20644b with [ret]
  all_goals try (first
    | (rw [ret]; exact SlotModel.ProcRecovery.Load.Caller.stackArea h 120 8 (by decide) (by decide))
    | exact SlotModel.ProcRecovery.Load.Caller.stackArea h 120 8 (by decide) (by decide)
    | (rw [ret]; omega)
    | omega)
  apply SCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simpa using a.ptr
  · simpa using a.offset
  · simpa using a.bytes
  · simpa using a.bytes
  · simpa using a.bp
  · simpa using a.proc
  · simpa using a.progress
  · simp [pushed]

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.fillCall {i : Fin 16}
    {s src info done len va filesz count : Addr} {x y z : View}
    (h : Direct.ProcRecovery.Load.Caller i s src info x)
    (a : Direct.ProcRecovery.Load.Clipped i s done len va filesz y z)
    (fill : filesz.toNat ≤ done.toNat) (size : z.regs[13] = count)
    (dst : Direct.ProcRecovery.Load.Destination i (physical i (done+va)) count.toNat)
    (back : UserRun.SlotBacked y.ram i) :
    SCert 9 z (SlotModel.ProcRecovery.Load.FillCall i s done (physical i (done+va)) count z) := by
  have pc : z.pc = 0x206370 := by rw [a.pc,ite_eq_left fill]
  have saved := a.toBase.returnSlot
  have sp : s-128#64+8#64 = s-120 := by bv_omega
  have hi := beq_eq_false_iff_ne.mpr dst.shift
  have mem := Direct.ProcRecovery.Load.Caller.scratchBack h
    (a.frame.trans (Direct.ProcRecovery.Load.Caller.scratchFrame h z.ram 0x206396)) back
  have e : (s-120).toNat = s.toNat-120 := h.below 120 (by decide)
  have slot := callSlot_lo h
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  apply SCert.atPc pc
  s_step ProcRecovery.Load.ip206370 with []
  s_step ProcRecovery.Load.ip206373 with [a.pa]
  s_step ProcRecovery.Load.ip206377 with [hi]
  s_step ProcRecovery.Load.ip206381 with [a.pa]
  s_step ProcRecovery.Load.ip206385 with [hi]
  s_step ProcRecovery.Load.ip206388 with [hi,a.pa]
  s_step ProcRecovery.Load.ip20638c with []
  s_step ProcRecovery.Load.ip20638e with []
  s_call ProcRecovery.Load.ip206391 to 0x206ef0 return 0x206396 with [saved]
  all_goals try (first
    | (rw [saved]; exact SlotModel.ProcRecovery.Load.Caller.stackArea h 120 8 (by decide) (by decide))
    | exact SlotModel.ProcRecovery.Load.Caller.stackArea h 120 8 (by decide) (by decide)
    | (rw [saved]; omega)
    | omega)
  apply SCert.done
  refine ⟨⟨rfl,?_,?_,?_,fun _ => dst.high,?_,
    SlotModel.ProcRecovery.Load.Caller.stackArea h 128 16 (by decide) (by decide),
    by decide,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · simp [sp]
  · simp [Direct.HighCopy.kva,BitVec.add_comm]
    exact (Direct.Form.test_equal _ _).trans hi
  · simpa [bump] using size
  · simpa [saved,pushed] using (dst.store mem).present
  · simp [sp,Direct.word64_at]
  · simp
  · simpa using a.bp
  · simpa using a.proc
  · simpa using a.progress
  · simpa using size
  · simp [pushed]

end Calls

stack_read ProcRecovery.Load.release
stack_read ProcRecovery.Load.leave
stack_read ProcRecovery.Load.classify
stack_read ProcRecovery.Load.advance
stack_read ProcRecovery.Load.stepBack
stack_read ProcRecovery.Load.mapStart
stack_read ProcRecovery.Load.mapTail
stack_read ProcRecovery.Load.segment
stack_read ProcRecovery.Load.copyTest
stack_read ProcRecovery.Load.lookup
stack_read ProcRecovery.Load.clip
stack_read ProcRecovery.Load.selectFile
stack_read ProcRecovery.Load.rangeCheck
stack_read ProcRecovery.Load.inodeBranch
stack_read ProcRecovery.Load.moduleBranch
stack_read ProcRecovery.Load.inodeCall
stack_read ProcRecovery.Load.inodeReturn
stack_read ProcRecovery.Load.fillCall
stack_read ProcRecovery.Load.fillReturn
stack_read ProcRecovery.Load.copyDone
stack_read ProcRecovery.Load.finish

end Kernel.Proofs.Direct.SlotModel.StackCopy
