import Kernel.Proofs.SlotStackEntry
import Kernel.Proofs.SlotTameTrack

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

stack_read HighCopy.copy_tail
stack_read HighCopy.copy_restore

section Entry
variable {s dst d a : Addr} {n : Nat} {x : View}

theorem PrepCopy.Bus.entryK (pc : x.pc = 0x206e60) (sp : x.regs[4] = s+8)
    (arg : x.regs[7] = dst) (len : x.regs[2] = bump n)
    (area : Inside Workspace s 8) (spill : n ≠ 0 → Separate s 8 a n) (bound : n < 2^64)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 8 ≤ 0x1240000) :
    SCert (5 + Direct.PrepCopy.Bus.setup n) x
      (Direct.PrepCopy.Loop x s dst d a n false 0x206e70 0x206e80 0) := by
  have off : x.regs[4] - 8#64 = s := by rw [sp]; exact BitVec.add_sub_cancel s 8
  have safe : Inside Workspace (x.regs[4]-8#64) 8 := off.symm ▸ area
  have form (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  have init := Direct.PrepCopy.Progress.start x.ram s d a x.regs[5] n false spill
  by_cases he : n = 0
  · subst n
    change SCert 5 _ _
    apply SCert.atPc pc
    s_store PrepCopy.Bus.ip206e60 tame (tame_pc (by decide) mxField_rfl) with [off,arg,len]
    · slot_guard [off,arg,len]
    · in_stack [off]
    s_step PrepCopy.Bus.ip206e61 with []
    s_step PrepCopy.Bus.ip206e64 with []
    s_step PrepCopy.Bus.ip206e67 with [off,arg,len]
    s_jcc PrepCopy.Bus.ip206e6a to 0x206e80 else 0x206e6c
    apply SCert.done
    refine ⟨?_,?_,?_,?_,?_,?_,init⟩
    · simp [form,Direct.PrepCopy.next,bump]
    · simp
    · simp
    · simp [len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨ne,_,_,sp,bp,_⟩ := keep
      simp [Ne.symm ne,Ne.symm sp,Ne.symm bp]
  · have ne := Direct.PrepCopy.bump_ne bound he
    rw [Direct.PrepCopy.Bus.setup,ite_eq_right he]
    apply SCert.atPc pc
    s_store PrepCopy.Bus.ip206e60 tame (tame_pc (by decide) mxField_rfl) with [off,arg,len]
    · slot_guard [off,arg,len]
    · in_stack [off]
    s_step PrepCopy.Bus.ip206e61 with []
    s_step PrepCopy.Bus.ip206e64 with []
    s_step PrepCopy.Bus.ip206e67 with [off,arg,len]
    s_jcc PrepCopy.Bus.ip206e6a to 0x206e80 else 0x206e6c
    simp only [form,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,ite_false]
    s_step PrepCopy.Bus.ip206e6c with []
    s_step PrepCopy.Bus.ip206e6e with []
    apply SCert.done
    refine ⟨?_,?_,?_,?_,?_,?_,init⟩
    · simp [Direct.PrepCopy.next,Ne.symm he]
    · simp
    · simp [he,bump]
    · simp [len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨na,nc,_,sp,bp,_⟩ := keep
      simp [Ne.symm na,Ne.symm nc,Ne.symm sp,Ne.symm bp]

end Entry

section Copy
variable {s ret dst d src a : Addr} {x y : View} {n i : Nat}
variable {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem HighCopy.copy_start_highK (h : SlotModel.HighCopy.Caller s ret dst d src a n x)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 16 ≤ 0x1240000) :
    SCert (5 + Direct.PrepCopy.Bus.setup n) x (Direct.HighCopy.Loop x s dst d a n 0) := by
  have low : Inside Workspace s 8 :=
    ⟨by have := h.stack.1; omega,h.stack.2.1,fun p l u => h.stack.2.2 p l (by omega)⟩
  exact PrepCopy.Bus.entryK h.pc h.sp h.arg h.len low h.spill h.bound lo (by omega)

theorem HighCopy.copy_cycle_tame (h : SlotModel.HighCopy.Caller s ret dst d src a n x)
    (rd : Direct.HighCopy.Stable D a n) (wr : Direct.HighCopy.Stable D d n)
    (log : Direct.HighCopy.Log J x.ram d a n)
    (offA : C → ∀ k, k < n → ¬ Kernel.Spec.PageTable.privatePage.contains (a + bump k))
    (offD : C → ∀ k, k < n → ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (away : ∀ k, k < n → ¬ K (d + bump k)) (kfree : ∀ p, K p → ¬ KStack p)
    (hi : i < n) (loop : Direct.HighCopy.Loop x s dst d a n i y) :
    HighCert.ATrackT C K D J 5 y (Direct.HighCopy.Loop x s dst d a n (i+1)) := by
  have pc : y.pc = 0x206e70 := loop.pc.trans (by simp [Direct.PrepCopy.next,Nat.ne_of_lt hi])
  have idx : y.regs[1] = bump i := loop.idx.trans (ite_eq_right (by omega))
  have source := (loop.regs 6 (by decide) (by decide)).trans h.srcReg
  have inp := h.input (by omega)
  have out := h.area (by omega)
  apply HighCert.ATrackT.atPc pc
  refine HighCert.ATrackT.memory (HighCert.ip206e70 (a+bump i) (rd i hi))
    (fun c z => _root_.Kernel.Proofs.Direct.SlotModel.SysTransition.read8_private _ _ _ z
      (Direct.HighCopy.one_private (offA c i hi)))
    rfl ?_ ?_ ?_ (tame_pc (by decide) mxField_rfl) fun _ => ?_
  · direct_regs [HighCert.Form.read8,source,idx]
    exact (inp.keep loop.mem.present).sub i 1 hi
  · intro _ _ _ mem
    cases mem
  · intro _ _ _ mem
    cases mem
  direct_regs [HighCert.Form.read8]
  refine HighCert.ATrackT.memory (HighCert.ip206e74 (d+bump i) (wr i hi))
    (fun c z => _root_.Kernel.Proofs.Direct.SlotModel.SlotModel.SysTransition.store8X_private
      _ _ _ _ z (Direct.HighCopy.one_private (offD c i hi)))
    rfl ?_ ?_ ?_ (tame_pc (by decide) mxField_rfl) fun _ => ?_
  · direct_regs [HighCert.Form.store8X,loop.ptr,idx]
    exact (out.keep loop.mem.present).sub i 1 hi
  · intro _ p v mem _
    revert mem
    try delta HighCert.Form.store8X
    try delta Direct.HighCert.Form.store8X
    simp [View.reg,Direct.Form.operandReg,gprNumber,rexR]
    intro mem
    obtain ⟨rfl,get⟩ := Direct.HighCopy.copy_log loop hi (inp.present i hi) mem
    exact log i hi v get
  · intro _ p v mem
    revert mem
    try delta HighCert.Form.store8X
    try delta Direct.HighCert.Form.store8X
    simp [View.reg,Direct.Form.operandReg,gprNumber,rexR]
    intro mem
    obtain ⟨rfl,_⟩ := Direct.HighCopy.copy_log loop hi (inp.present i hi) mem
    exact away i hi
  · try delta HighCert.Form.store8X
    try delta Direct.HighCert.Form.store8X
    direct_regs [View.reg,Direct.Form.operandReg,gprNumber,rexR]
    exact HighCert.ATrackT.ofStack
      (Local.Kernel.Proofs.Direct.SlotModel.HighCopy.copy_tail (h.buffers (by omega)) h.bound hi loop)
      kfree

theorem HighCopy.memcpy_tame (h : SlotModel.HighCopy.Caller s ret dst d src a n x)
    (rd : Direct.HighCopy.Stable D a n) (wr : Direct.HighCopy.Stable D d n)
    (log : Direct.HighCopy.Log J x.ram d a n)
    (offA : C → ∀ k, k < n → ¬ Kernel.Spec.PageTable.privatePage.contains (a + bump k))
    (offD : C → ∀ k, k < n → ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (away : ∀ k, k < n → ¬ K (d + bump k)) (kfree : ∀ p, K p → ¬ KStack p)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 16 ≤ 0x1240000) :
    HighCert.ATrackT C K D J (Direct.HighCopy.cost n) x (Direct.HighCopy.Post s ret dst d a n x) :=
  (HighCert.ATrackT.ofStack (HighCopy.copy_start_highK h lo hi) kfree).bind fun _ start =>
    (HighCert.ATrackT.iterate (Direct.HighCopy.Loop x s dst d a n)
      (fun lt => HighCopy.copy_cycle_tame h rd wr log offA offD away kfree lt)
      n (Nat.zero_add n) start).bind fun _ done =>
        HighCert.ATrackT.ofStack
          (Local.Kernel.Proofs.Direct.SlotModel.HighCopy.copy_restore h.stack h.target h.disjoint
            h.fetch h.len done) kfree

end Copy
end Kernel.Proofs.Direct.SlotModel.StackCopy
