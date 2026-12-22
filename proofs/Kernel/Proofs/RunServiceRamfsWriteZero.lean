import Kernel.Proofs.SlotStackPublicCopy
import Kernel.Proofs.HighCopySlot

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

stack_read HighCopy.zero_tail
stack_read HighCopy.zero_restore
stack_read HighCopy.fill_tail
stack_read HighCopy.fill_restore

section Zero
variable {s ret dst d p : Addr} {x y : View} {i : Nat}
variable {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem ZeroPage.entryK (pc : x.pc = 0x206f40) (arg : x.regs[7] = p)
    (h : BusMemory.High dst p 4096) (stack : Inside Workspace (x.regs[4]-8) 8)
    (lo : 0x1220000 ≤ (x.regs[4]-8).toNat) (hi : (x.regs[4]-8).toNat + 8 ≤ 0x1240000) :
    SCert 10 x (Direct.ZeroPage.Entered x dst) := by
  have choose : (p >>> 32 == 0) = false :=
    beq_eq_false_iff_ne.mpr (Direct.HighCopy.high_bits h.lo)
  have addr : 0xffff800000000000#64 + p = dst := Direct.HighCopy.kvaddr h
  apply SCert.atPc pc
  s_store ZeroPage.ip206f40 tame (tame_pc (by decide) mxField_rfl) with [arg,choose,addr]
  · first | exact stack | slot_guard [arg,choose,addr]
  · first | exact InStack.store lo hi | in_stack []
  s_step ZeroPage.ip206f41 with []
  s_step ZeroPage.ip206f44 with []
  s_step ZeroPage.ip206f47 with [arg,choose,addr]
  s_step ZeroPage.ip206f4b with [arg,choose,addr]
  s_step ZeroPage.ip206f55 with [arg,choose,addr]
  s_step ZeroPage.ip206f58 with [arg,choose,addr]
  s_step ZeroPage.ip206f5b with [arg,choose,addr]
  s_step ZeroPage.ip206f5f with []
  s_step ZeroPage.ip206f61 with []
  apply SCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  · have form (af : Bool) : condHolds 4#4 (testSpec af (p >>> 32) (p >>> 32)) = false :=
      (Form.test_equal _ _).trans choose
    simp [form]
  · simp
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨a,b,c,d⟩ := free
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]
  · exact ⟨_,rfl⟩

theorem HighCopy.zero_startK (h : SlotModel.HighCopy.ZeroCaller s ret dst d x)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 16 ≤ 0x1240000) :
    SCert 10 x (Direct.HighCopy.ZeroLoop x s dst d 0) := by
  have eq : x.regs[4]-8 = s := by rw [h.sp,BitVec.add_sub_cancel]
  refine (ZeroPage.entryK h.pc h.arg h.high (HighCopy.saved h.sp h.stack)
    (by rw [eq]; exact lo) (by rw [eq]; omega)).weaken fun y e => ?_
  have ram : y.ram = memStore x.ram s x.regs[5] := by rw [e.ram,eq]
  refine ⟨e.pc,e.ptr,e.index,e.stack.trans eq,?_,e.flags,fun f => by contradiction,
    fun _ hi => by omega,?_,?_⟩
  · exact e.regs.mono (by simp)
  · rw [ram]; exact Frame.refl _
  · rw [ram]; exact memStore_isSome _ _ _

theorem zero_word_private (x : View)
    (off : ∀ j, j < 8 → ¬ Kernel.Spec.PageTable.privatePage.contains (p + bump j)) :
    SysTransition.PrivateLocal
      (SlotModel.HighCert.Form.storeImm p 0x48 (.sib 0 (some 1) 3 .none) 0) x := by
  intro m fr g
  change SlotModel.HighCert.Store x.ram (x.ea (.sib 0 (some 1) 3 .none)
    (7+(AddrMode.sib 0 (some 1) 3 .none).tail.length)) p 8 at g
  exact ⟨SysTransition.region_private g off fr,fun _ => rfl⟩

theorem HighCopy.zero_cycle_tameP (h : SlotModel.HighCopy.ZeroCaller s ret dst d x)
    (offD : C → ∀ k, k < 4096 → ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (away : ∀ k, k < 4096 → ¬ K (d + bump k)) (kfree : ∀ p, K p → ¬ KStack p)
    (dest : HighCert.OffKey w d 4096) (log : ∀ k, k < 4096 → J (d + bump k) 0)
    (hi : i < 512) (loop : Direct.HighCopy.ZeroLoop x s dst d i y) :
    HighCert.ATrackTP w C K D J 4 y (Direct.HighCopy.ZeroLoop x s dst d (i+1)) := by
  have pc : y.pc = 0x206f70 := loop.pc.trans (by simp [Direct.ZeroPage.next,Nat.ne_of_lt hi])
  have area : SlotModel.HighCert.Store x.ram dst d 4096 := ⟨.inl h.high,h.present⟩
  have stable : Direct.HighCopy.Stable D (Direct.ZeroPage.offset d i) 8 :=
    Direct.HighCopy.high_stable (h.high.sub (8*i) 8 (by omega))
  have off : C → ∀ j, j < 8 →
      ¬ Kernel.Spec.PageTable.privatePage.contains (Direct.ZeroPage.offset d i + bump j) := by
    intro c j hj
    have e : Direct.ZeroPage.offset d i + bump j = d + bump (8*i+j) := by
      show d + bump (8*i) + bump j = _
      rw [BitVec.add_assoc,bump_add]
    rw [e]
    exact offD c _ (by omega)
  apply HighCert.ATrackTP.atPc pc
  refine HighCert.ATrackTP.memory (HighCert.ip206f70 (Direct.ZeroPage.offset d i) stable)
    (HighCert.Form.storeImm_public _ _ _ (dest.sub (8*i) 8 (by omega)))
    (fun c z => zero_word_private z (off c))
    rfl ?_ ?_ ?_ (tame_pc (by decide) mxField_rfl) fun _ => ?_
  · direct_regs [HighCert.Form.storeImm,loop.ptr,loop.index,Direct.scaled]
    exact (area.keep loop.keep).sub (8*i) 8 (by omega)
  · intro _ q v mem _
    obtain ⟨k,hk,rfl,rfl⟩ := Direct.HighCopy.zero_log (d := d) hi mem
    exact log k hk
  · intro _ q v mem
    obtain ⟨k,hk,rfl,_⟩ := Direct.HighCopy.zero_log (d := d) hi mem
    exact away k hk
  · exact HighCert.ATrackTP.ofStack
      (Local.Kernel.Proofs.Direct.SlotModel.HighCopy.zero_tail h hi loop) kfree

theorem HighCopy.kzero_page_tameP (h : SlotModel.HighCopy.ZeroCaller s ret dst d x)
    (offD : C → ∀ k, k < 4096 → ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (away : ∀ k, k < 4096 → ¬ K (d + bump k)) (kfree : ∀ p, K p → ¬ KStack p)
    (dest : HighCert.OffKey w d 4096) (log : ∀ k, k < 4096 → J (d + bump k) 0)
    (slo : 0x1220000 ≤ s.toNat) (shi : s.toNat + 16 ≤ 0x1240000) :
    HighCert.ATrackTP w C K D J 2060 x (Direct.HighCopy.ZeroPost s ret dst d x) :=
  (HighCert.ATrackTP.ofStack (HighCopy.zero_startK h slo shi) kfree).bind (k := 2050) fun _ start =>
    (HighCert.ATrackTP.iterate (Direct.HighCopy.ZeroLoop x s dst d)
      (fun lt => HighCopy.zero_cycle_tameP h offD away kfree dest log lt)
      512 rfl start).bind (k := 2) fun _ done =>
        HighCert.ATrackTP.ofStack
          (Local.Kernel.Proofs.Direct.SlotModel.HighCopy.zero_restore h done) kfree

end Zero

section Fill
variable {s ret dst d : Addr} {x y : View} {n i : Nat}
variable {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem HighCopy.fill_startK (h : SlotModel.HighCopy.FillCaller s ret dst d n x)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 16 ≤ 0x1240000) :
    SCert (5+Direct.Fill.setup n) x (Direct.HighCopy.FillLoop x s dst d n 0) := by
  have off : x.regs[4] - 8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel s 8
  have area : Inside Workspace s 8 := off ▸ HighCopy.saved h.sp h.stack
  have form (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  by_cases he : n = 0
  · subst n
    change SCert 5 _ _
    apply SCert.atPc h.pc
    s_store Fill.ip206ef0 tame (tame_pc (by decide) mxField_rfl) with [off,h.arg,h.len]
    · first | exact area | (rw [off]; exact area) | slot_guard [off,h.arg,h.len]
    · in_stack [off]
    s_step Fill.ip206ef1 with []
    s_step Fill.ip206ef4 with []
    s_step Fill.ip206ef7 with [off,h.arg,h.len]
    s_jcc Fill.ip206efa to 0x206f0c else 0x206efc
    apply SCert.done
    refine ⟨?_,?_,?_,?_,?_,?_,⟨_,rfl⟩,by omega,fun _ => ⟨_,rfl⟩,fun _ hi => by omega,
      Frame.refl _,memStore_isSome _ _ _⟩
    · simp [form,Direct.Fill.next,bump]
    · simp
    · simp
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨bp,ne,_,sp⟩ := keep
      simp [Ne.symm ne,Ne.symm sp,Ne.symm bp]
  · have bound := (h.high he).hi
    have ne : bump n ≠ 0 := by
      intro eq
      have t := congrArg BitVec.toNat eq
      rw [bump,addr_nat (by omega)] at t
      change n = 0 at t
      omega
    rw [Direct.Fill.setup,ite_eq_right he]
    apply SCert.atPc h.pc
    s_store Fill.ip206ef0 tame (tame_pc (by decide) mxField_rfl) with [off,h.arg,h.len]
    · first | exact area | (rw [off]; exact area) | slot_guard [off,h.arg,h.len]
    · in_stack [off]
    s_step Fill.ip206ef1 with []
    s_step Fill.ip206ef4 with []
    s_step Fill.ip206ef7 with [off,h.arg,h.len]
    s_jcc Fill.ip206efa to 0x206f0c else 0x206efc
    simp only [form,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,ite_false]
    s_step Fill.ip206efc with []
    s_step Fill.ip206efe with []
    apply SCert.done
    refine ⟨?_,?_,?_,?_,?_,?_,⟨_,rfl⟩,by omega,fun e => False.elim (he e),
      fun _ hi => by omega,Frame.refl _,memStore_isSome _ _ _⟩
    · simp [Direct.Fill.next,Ne.symm he]
    · simp
    · simp [he,bump]
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨bp,na,nc,sp⟩ := keep
      simp [Ne.symm na,Ne.symm nc,Ne.symm sp,Ne.symm bp]

theorem HighCopy.fill_cycle_tameP (h : SlotModel.HighCopy.FillCaller s ret dst d n x)
    (offD : C → ∀ k, k < n → ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (away : ∀ k, k < n → ¬ K (d + bump k)) (kfree : ∀ p, K p → ¬ KStack p)
    (dest : HighCert.OffKey w d n) (log : ∀ k, k < n → J (d + bump k) (Direct.Fill.value x))
    (hi : i < n) (loop : Direct.HighCopy.FillLoop x s dst d n i y) :
    HighCert.ATrackTP w C K D J 4 y (Direct.HighCopy.FillLoop x s dst d n (i+1)) := by
  have pc : y.pc = 0x206f00 := loop.pc.trans (by simp [Direct.Fill.next,Nat.ne_of_lt hi])
  have high := h.high (by omega)
  have area : SlotModel.HighCert.Store x.ram dst d n := ⟨.inl high,h.present⟩
  have index : y.regs[1] = bump i := loop.index.trans (ite_eq_right (by omega))
  have srcReg := loop.regs 6 (by decide) (by decide)
  apply HighCert.ATrackTP.atPc pc
  refine HighCert.ATrackTP.memory
    (HighCert.ip206f00 (d+bump i) (Direct.HighCopy.high_stable high i hi))
    (SlotModel.HighCert.Form.store8X_public _ _ _ (dest.sub i 1 hi))
    (fun c z => _root_.Kernel.Proofs.Direct.SlotModel.SlotModel.SysTransition.store8X_private
      _ _ _ _ z (Direct.HighCopy.one_private (offD c i hi)))
    rfl ?_ ?_ ?_ (tame_pc (by decide) mxField_rfl) fun _ => ?_
  · direct_regs [HighCert.Form.store8X,loop.ptr,index]
    exact (area.keep loop.keep).sub i 1 hi
  · intro _ q v mem _
    change (q,v) ∈ (Write.store (d+bump i) (y.regs[6].setWidth 8)).journal at mem
    rw [srcReg] at mem
    obtain ⟨rfl,rfl⟩ := Direct.HighCopy.fill_log (x := x) (d := d) (i := i) mem
    exact log i hi
  · intro _ q v mem
    change (q,v) ∈ (Write.store (d+bump i) (y.regs[6].setWidth 8)).journal at mem
    rw [srcReg] at mem
    obtain ⟨rfl,_⟩ := Direct.HighCopy.fill_log (x := x) (d := d) (i := i) mem
    exact away i hi
  · try delta HighCert.Form.store8X
    try delta Direct.HighCert.Form.store8X
    direct_regs [View.reg,Direct.Form.operandReg,gprNumber,rexR,srcReg]
    exact HighCert.ATrackTP.ofStack
      (Local.Kernel.Proofs.Direct.SlotModel.HighCopy.fill_tail h hi loop) kfree

theorem HighCopy.memset_tameP (h : SlotModel.HighCopy.FillCaller s ret dst d n x)
    (offD : C → ∀ k, k < n → ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (away : ∀ k, k < n → ¬ K (d + bump k)) (kfree : ∀ p, K p → ¬ KStack p)
    (dest : HighCert.OffKey w d n) (log : ∀ k, k < n → J (d + bump k) (Direct.Fill.value x))
    (slo : 0x1220000 ≤ s.toNat) (shi : s.toNat + 16 ≤ 0x1240000) :
    HighCert.ATrackTP w C K D J (Direct.Fill.cost n) x (Direct.HighCopy.FillPost s ret dst d n x) :=
  (HighCert.ATrackTP.ofStack (HighCopy.fill_startK h slo shi) kfree).bind fun _ start =>
    (HighCert.ATrackTP.iterate (Direct.HighCopy.FillLoop x s dst d n)
      (fun lt => HighCopy.fill_cycle_tameP h offD away kfree dest log lt)
      n (Nat.zero_add n) start).bind fun _ done =>
        HighCert.ATrackTP.ofStack
          (Local.Kernel.Proofs.Direct.SlotModel.HighCopy.fill_restore h done) kfree

end Fill

end Kernel.Proofs.Direct.SlotModel.StackCopy
