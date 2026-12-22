import Kernel.Proofs.RoleLoaderValidateSlot
import Kernel.Proofs.SlotStackEntry
import Kernel.Proofs.HighCopyStackLoop
import Kernel.Proofs.SysTransitionHistoryRefusal

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

stack_read Cert.retTo

section Magic
open Kernel.Proofs.Direct.ProcRecovery.Magic (cmpByte)
open Kernel.Proofs.Direct.SlotModel.ProcRecovery.Magic (cmpByte_ok cmpByte_local)

structure SPair (pc a next : Addr) (v : BitVec 8) : Prop where
  run : ∀ {x : View}, x.pc = pc → SCert 2 x (fun y =>
    y.pc = (if memLoad x.ram a 8 = v then next else 0x206198) ∧ y.regs = x.regs ∧ y.ram = x.ram)

theorem SPair.ofSlot {pc a mid next : Addr} {disp jump : BitVec 32} {v : UInt8}
    (cmp : SlotModel.Site pc (cmpByte (.rip disp) v)) (jne : SlotModel.Site mid (Form.jcc32 5 jump))
    (ea : pc+7+disp.signExtend 64 = a) (afterCmp : pc+7 = mid)
    (dest : mid+6+jump.signExtend 64 = 0x206198) (fall : mid+6 = next)
    (inp : Inside Direct.Inputs a 1) : SPair pc a next v.toBitVec := by
  constructor
  intro x ip
  refine SCert.issue cmp ip ?_ (fun _ => InStack.nil) (tame_auto cmp bool_true_rfl mxField_rfl)
    fun _ => ?_
  · change Inside Direct.Inputs (x.pc+7+disp.signExtend 64) 1
    rw [ip,ea]; exact inp
  change SCert 1 ⟨x.pc+7,x.regs,(cmpSpec (memLoad x.ram
    (x.pc+7+disp.signExtend 64) 8) (v.toBitVec.signExtend 8)).store x.flags,x.ram⟩ _
  rw [ip,ea,afterCmp]
  refine Rules.jcc32 jne 0x206198 next dest fall (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  have ne (b c : BitVec 8) : condHolds 5#4 (cmpSpec b c) = !(b == c) := neq_branch b c
  simp [ne]

theorem stackCheckElfMagicPrefix : SPair 0x205f7e 0x629580 0x205f8b 0x7f := by
  have cmp : Site 0x205f7e (cmpByte (.rip 0x4235fb) 0x7f) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205f85 (Form.jcc32 5 0x20d) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact SPair.ofSlot cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (show Inside Direct.Inputs 0x629580 1 by direct_bounds)

theorem stackCheckElfMagicE : SPair 0x205f8b 0x629581 0x205f98 0x45 := by
  have cmp : Site 0x205f8b (cmpByte (.rip 0x4235ef) 0x45) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205f92 (Form.jcc32 5 0x200) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact SPair.ofSlot cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (show Inside Direct.Inputs 0x629581 1 by direct_bounds)

theorem stackCheckElfMagicL : SPair 0x205f98 0x629582 0x205fa5 0x4c := by
  have cmp : Site 0x205f98 (cmpByte (.rip 0x4235e3) 0x4c) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205f9f (Form.jcc32 5 0x1f3) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact SPair.ofSlot cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (show Inside Direct.Inputs 0x629582 1 by direct_bounds)

theorem stackCheckElfMagicF : SPair 0x205fa5 0x629583 0x205fb2 0x46 := by
  have cmp : Site 0x205fa5 (cmpByte (.rip 0x4235d7) 0x46) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205fac (Form.jcc32 5 0x1e6) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact SPair.ofSlot cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (show Inside Direct.Inputs 0x629583 1 by direct_bounds)

theorem stackCheckElfClass64 : SPair 0x205fb2 0x629584 0x205fbf 0x2 := by
  have cmp : Site 0x205fb2 (cmpByte (.rip 0x4235cb) 0x2) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205fb9 (Form.jcc32 5 0x1d9) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact SPair.ofSlot cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (show Inside Direct.Inputs 0x629584 1 by direct_bounds)

theorem stackCheckElfLittleEndian : SPair 0x205fbf 0x629585 0x205fcc 0x1 := by
  have cmp : Site 0x205fbf (cmpByte (.rip 0x4235bf) 0x1) :=
    ⟨cmpByte_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
      cmpByte_local _ _,by decide +kernel,by intro s t; rfl⟩
  have jne : Site 0x205fc6 (Form.jcc32 5 0x1cc) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩
  exact SPair.ofSlot cmp jne (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    (show Inside Direct.Inputs 0x629585 1 by direct_bounds)

structure SChain (pc dst : Addr) where
  valid : Ram → Bool
  cost : Ram → Nat
  run : ∀ {x : View}, x.pc = pc →
    SCert (cost x.ram) x (SlotModel.ProcRecovery.Magic.Post dst (valid x.ram) x)

def SChain.stop (dst : Addr) : SChain dst dst :=
  ⟨fun _ => true,fun _ => 0,fun ip => .done ⟨ip,rfl,rfl⟩⟩

def SPair.thenCheck {pc a next dst : Addr} {v : BitVec 8}
    (test : SPair pc a next v) (tail : SChain next dst) : SChain pc dst where
  valid m := (memLoad m a 8 == v) && tail.valid m
  cost m := if memLoad m a 8 = v then 2 + tail.cost m else 2
  run := by
    intro x ip
    by_cases e : memLoad x.ram a 8 = v
    · rw [ite_eq_left e,beq_iff_eq.mpr e,Bool.true_and]
      refine (test.run ip).bind ?_
      rintro y ⟨p,r,m⟩
      rw [ite_eq_left e] at p
      have t := tail.run p
      rw [m] at t
      exact t.weaken fun _ z => ⟨z.pc,z.regs.trans r,z.ram.trans m⟩
    · rw [ite_eq_right e,beq_eq_false_iff_ne.mpr e,Bool.false_and]
      refine (test.run ip).weaken ?_
      rintro y ⟨p,r,m⟩
      rw [ite_eq_right e] at p
      exact ⟨p,r,m⟩

def schecks : SChain 0x205f7e 0x205fcc :=
  stackCheckElfMagicPrefix.thenCheck (stackCheckElfMagicE.thenCheck (stackCheckElfMagicL.thenCheck (stackCheckElfMagicF.thenCheck
    (stackCheckElfClass64.thenCheck (stackCheckElfLittleEndian.thenCheck (SChain.stop 0x205fcc))))))

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Magic.run {x : View} (ip : x.pc = 0x205f7e) :
    SCert (SlotModel.ProcRecovery.Magic.checks.cost x.ram) x
      (SlotModel.ProcRecovery.Magic.Post 0x205fcc (SlotModel.ProcRecovery.Magic.checks.valid x.ram) x) :=
  schecks.run ip

end Magic

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Rd64.atCall {s ret a : Addr} {x : View}
    (site : Direct.ProcRecovery.Rd64.ReadAt ret a) (low : 0x123fe10 ≤ s.toNat)
    (high : s.toNat ≤ 0x123fec0) (pc : x.pc = 0x206240) (sp : x.regs[4] = s + 8)
    (arg : x.regs[7] = a) (fetch : memLoad x.ram (s + 8) 64 = ret) :
    SCert 5 x (Direct.ProcRecovery.Rd64.Post s ret a x) := by
  have within : 0x629580 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x629940 := by
    cases site with
    | offset | entry => decide
    | segment i =>
      have addr := addr_sum (0x6295c0 : Addr) (56 * i.val)
        (by simp only [BitVec.reduceToNat]; omega)
      simp only [BitVec.reduceToNat] at addr
      rw [BitVec.toNat_add, addr]
      simp only [BitVec.reduceToNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have target : ret.toNat < 2^30 := by cases site <;> decide
  have off : x.regs[4] - 8#64 = s := by rw [sp]; exact BitVec.add_sub_cancel _ _
  have stack : Inside SlotModel.Workspace s 16 :=
    ⟨by omega,by omega,fun _ lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩
  have top : Inside SlotModel.Workspace s 8 :=
    ⟨by omega,by omega,fun _ lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩
  have saved : Inside Direct.Inputs s 8 := top.mono fun _ => SlotModel.Workspace.input
  have second : Inside Direct.Inputs (s + 8) 8 :=
    (stack.sub 8 8 (by decide)).mono fun _ => SlotModel.Workspace.input
  have area : Inside Direct.Inputs a 8 :=
    ⟨by omega,by omega,fun _ lo hi => .inl (.inl ⟨by omega,by omega⟩)⟩
  have get : memLoad (memStore x.ram s x.regs[5]) (s + 8) 64 = ret := by
    rw [read_past _ _ _ _ _ ?_,fetch]
    unfold Separate
    rw [show (s+8).toNat = s.toNat + 8 from addr_sum _ 8 (by omega)]
    omega
  have past : memLoad (memStore x.ram s x.regs[5]) a 64 = memLoad x.ram a 64 :=
    read_past x.ram s x.regs[5] a 64 (by unfold Separate; omega)
  apply SCert.atPc pc
  s_store ProcRecovery.Rd64.ip206240 tame (tame_pc (by decide) mxField_rfl) with [off]
  · first | exact top | (rw [off]; exact top)
  · in_stack [off]
  s_step ProcRecovery.Rd64.ip206241 with []
  s_step ProcRecovery.Rd64.ip206244 with [arg]
  all_goals try exact area
  s_step ProcRecovery.Rd64.ip206247 with [off]
  all_goals try exact saved
  refine Rules.retTo ProcRecovery.Rd64.ip206248 ret target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,off] using second
  · simpa [View.sp,View.reg,off] using get
  apply SCert.done
  refine ⟨rfl,?_,?_,?_,rfl,?_⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simp [View.put,past]
  · intro j hj keep
    simp at keep
    obtain ⟨na,sp'⟩ := keep
    by_cases bp : j = 5
    · subst j
      simp [View.put]
    · simp [View.put,Ne.symm sp',Ne.symm bp,Ne.symm na]
  · simp

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate.save {s ret src info : Addr} {x : View}
    (h : Direct.ProcRecovery.Validate.Caller s ret src info x) :
    SCert 7 x (Direct.UserCopy.Pushed 0x205f00 (s+104) x) := by
  have low := h.low
  have high := h.high
  have e : (s+104).toNat = s.toNat+104 := addr_sum s 104 (by omega)
  exact UserCopy.saveAtK Direct.ProcRecovery.Validate.pushes (by decide) h.pc
    (by rw [h.sp]; bv_omega) (SlotModel.ProcRecovery.Validate.Caller.saved h) (by omega) (by omega)

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Source.enter {s src off : Addr} {n : Nat}
    {x : View} (h : Direct.ProcRecovery.Source.Caller s src off n x) :
    SCert 7 x (Direct.ProcRecovery.Source.Entered s src x) := by
  have p : x.regs[4] - 8#64 = s + 16#64 := by rw [h.sp]; bv_omega
  have q : s + 16#64 - 8#64 = s + 8#64 := by bv_omega
  have r : s + 8#64 - 8#64 = s := BitVec.add_sub_cancel _ _
  have low := h.low
  have high := h.high
  have st := SlotModel.ProcRecovery.Source.Caller.stack h
  have top : Inside SlotModel.Workspace s 8 := ⟨by omega,by omega,
    fun _ lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩
  have e8 : (s+8#64).toNat = s.toNat+8 := addr_sum s 8 (by omega)
  have e16 : (s+16#64).toNat = s.toNat+16 := addr_sum s 16 (by omega)
  have nz : bump n ≠ 0 := by
    intro he
    have v := congrArg BitVec.toNat he
    have := h.pos
    have := h.limit
    rw [bump,addr_nat (by omega)] at v
    change n = 0 at v
    omega
  have form (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Direct.Form.test_equal _ _
  apply SCert.atPc h.pc
  s_store ProcRecovery.Source.ip2061b0 tame (tame_pc (by decide) mxField_rfl) with [p]
  · exact st.sub 16 8 (by decide)
  · in_stack [p,e16]
  s_step ProcRecovery.Source.ip2061b1 with []
  s_store ProcRecovery.Source.ip2061b4 tame (tame_pc (by decide) mxField_rfl) with [p,q]
  · exact st.sub 8 8 (by decide)
  · in_stack [p,q,e8]
  s_store ProcRecovery.Source.ip2061b5 tame (tame_pc (by decide) mxField_rfl) with [p,q,r]
  · exact top
  · in_stack [p,q,r]
  s_step ProcRecovery.Source.ip2061b6 with [p,q,r,h.cx]
  s_jcc ProcRecovery.Source.ip2061b9 to 0x206237 else 0x2061bb
  simp only [form,beq_eq_false_iff_ne.mpr nz,Bool.false_eq_true,↓reduceIte]
  s_step ProcRecovery.Source.ip2061bb with [h.di]
  all_goals try exact (SlotModel.ProcRecovery.Source.Caller.desc h).1.sub 16 8 (by decide)
  apply SCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simpa [h.di,Direct.ProcRecovery.Source.pushed] using Direct.ProcRecovery.Source.Caller.readSize h
  · intro j hj keep
    simp at keep
    obtain ⟨ax,sp,bp⟩ := keep
    simp [Ne.symm ax,Ne.symm sp,Ne.symm bp]

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Source.ramfsArgs {s src off : Addr} {n : Nat}
    {x y : View} (h : Direct.ProcRecovery.Source.Caller s src off n x)
    (r : Direct.ProcRecovery.Source.Ready s 0x2061e1 x y) :
    SCert 3 y (Direct.ProcRecovery.Source.Ramfs s src off n x) := by
  have di := (r.regs 7 (by decide) (by decide)).trans h.di
  have si := (r.regs 6 (by decide) (by decide)).trans h.si
  have dx := (r.regs 2 (by decide) (by decide)).trans h.dx
  have cx := (r.regs 1 (by decide) (by decide)).trans h.cx
  have low := h.low
  have high := h.high
  have e : (s-8).toNat = s.toNat-8 := Direct.ProcRecovery.Source.Caller.below h 8 (by decide)
  apply SCert.atPc r.ip
  s_step ProcRecovery.Source.ip2061e1 with [di]
  all_goals try exact (SlotModel.ProcRecovery.Source.Caller.desc h).1.sub 4 4 (by decide)
  s_step ProcRecovery.Source.ip2061e4 with []
  s_call ProcRecovery.Source.ip2061e7 to 0x203380 return 0x2061ec with [r.sp]
  all_goals try (first
    | (rw [r.sp]; exact SlotModel.ProcRecovery.Source.Caller.push h)
    | exact SlotModel.ProcRecovery.Source.Caller.push h
    | (rw [r.sp]; omega)
    | omega)
  apply SCert.done
  refine ⟨⟨rfl,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · simp
  · intro j hj keep
    have free : j ∉ [0,4,5,8,9] := fun m => keep (by simp [Direct.ProcRecovery.Source.scratch]; simp at m; grind)
    have nb : 3 ≠ j := fun e => keep (by simp [Direct.ProcRecovery.Source.scratch,e])
    have np : 4 ≠ j := fun e => keep (by simp [Direct.ProcRecovery.Source.scratch,e])
    have nd : 7 ≠ j := fun e => keep (by simp [Direct.ProcRecovery.Source.scratch,e])
    simp [nb,np,nd,r.regs j hj free]
  · simp [Direct.ProcRecovery.Source.called,r.mem]
  · simpa [di,r.mem] using congrArg (fun v : BitVec 32 => v.setWidth 64)
      (Direct.ProcRecovery.Source.Caller.readIno h)
  · simpa using si
  · simpa using dx
  · simpa using cx
  · simpa using cx

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Validate.ramfsArgs {s ret src info : Addr}
    {x y : View} (h : Direct.ProcRecovery.Validate.Caller s ret src info x)
    (a : Direct.ProcRecovery.Validate.Selected s src info x y)
    (k : KernelObjects.ElfLoader.elfSrcKind x.ram src ≠ 0) :
    SCert 6 y (Direct.ProcRecovery.Validate.Ramfs s src info x) := by
  have pc : y.pc = 0x205f2b := by rw [a.pc,ite_eq_right k]
  have st : Direct.ProcRecovery.Table.Stack s y := ⟨a.sp,h.low,h.high⟩
  have ino : memLoad y.ram (src + 4#64) 32 = KernelObjects.ElfLoader.elfSrcIno x.ram src := by
    rw [a.mem]
    exact (Direct.ProcRecovery.Validate.Caller.descriptorFrame h).load (n := 32)
      ((Direct.ProcRecovery.Validate.Caller.area h).sub 4 4 (by decide))
  have low := h.low
  have high := h.high
  have e : (s+24).toNat = s.toNat+24 := addr_sum s 24 (by omega)
  apply SCert.atPc pc
  s_step ProcRecovery.Validate.ip205f2b with []
  s_step ProcRecovery.Validate.ip205f2e with [a.di]
  all_goals try exact (SlotModel.ProcRecovery.Validate.Caller.input h).sub 4 4 (by decide)
  s_step ProcRecovery.Validate.ip205f31 with []
  s_step ProcRecovery.Validate.ip205f36 with []
  s_step ProcRecovery.Validate.ip205f3b with []
  s_call ProcRecovery.Validate.ip205f3d to 0x203380 return 0x205f42 with [st.slot]
  all_goals try (first
    | (rw [st.slot]; exact SlotModel.ProcRecovery.Table.Stack.store st)
    | exact SlotModel.ProcRecovery.Table.Stack.store st
    | (rw [st.slot]; omega)
    | omega)
  apply SCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · simp
  · simpa using a.bp
  · simpa using a.error
  · simpa using a.r13
  · simp
  · simp [a.mem]
  · simp [ino]
  · simp
  · simp [KernelObjects.ElfLoader.elfEhdrAddr]
  · simp

stack_read WordCompare.Elf.run

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Table.offsetArgs {s : Addr} {x : View}
    (h : Direct.ProcRecovery.Table.Stack s x) (pc : x.pc = 0x20600c) :
    SCert 2 x (Direct.ProcRecovery.Table.Setup s 0x206016 0x6295a0 x) := by
  have low := h.low
  have high := h.high
  have e : (s+24#64).toNat = s.toNat+24 := addr_sum s 24 (by omega)
  apply SCert.atPc pc
  s_step ProcRecovery.Table.ip20600c with []
  s_call ProcRecovery.Table.ip206011 to 0x206240 return 0x206016 with [h.slot]
  all_goals try (first
    | (rw [h.slot]; exact SlotModel.ProcRecovery.Table.Stack.store h)
    | exact SlotModel.ProcRecovery.Table.Stack.store h
    | (rw [h.slot]; omega)
    | omega)
  apply SCert.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Table.entryArgs {s : Addr} {x : View}
    (h : Direct.ProcRecovery.Table.Stack s x) (pc : x.pc = 0x206036) :
    SCert 2 x (Direct.ProcRecovery.Table.Setup s 0x206040 0x629598 x) := by
  have low := h.low
  have high := h.high
  have e : (s+24#64).toNat = s.toNat+24 := addr_sum s 24 (by omega)
  apply SCert.atPc pc
  s_step ProcRecovery.Table.ip206036 with []
  s_call ProcRecovery.Table.ip20603b to 0x206240 return 0x206040 with [h.slot]
  all_goals try (first
    | (rw [h.slot]; exact SlotModel.ProcRecovery.Table.Stack.store h)
    | exact SlotModel.ProcRecovery.Table.Stack.store h
    | (rw [h.slot]; omega)
    | omega)
  apply SCert.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp

theorem Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Table.args {s src off : Addr} {ph : BitVec 16}
    {x : View} (h : Direct.ProcRecovery.Table.Stack s x) (d : Direct.ProcRecovery.Table.Descriptor s src)
    (pc : x.pc = 0x206016) (r15 : x.regs[15] = src) (r14 : x.regs[14] = ph.setWidth 64)
    (ax : x.regs[0] = off) (lo : 1 ≤ ph.toNat) (hi : ph.toNat ≤ 16) :
    SCert 6 x (Direct.ProcRecovery.Table.Called s src off ph x) := by
  have low := h.low
  have high := h.high
  have e : (s+24#64).toNat = s.toNat+24 := addr_sum s 24 (by omega)
  apply SCert.atPc pc
  s_step ProcRecovery.ip206016 with [Direct.ProcRecovery.imul32Imm8X,Direct.UserMap.imul_value,r14]
  s_step ProcRecovery.ip20601a with [Direct.ProcRecovery.movzx16]
  s_step ProcRecovery.Table.ip20601d with []
  s_step ProcRecovery.Table.ip206022 with []
  s_step ProcRecovery.Table.ip206025 with []
  s_call ProcRecovery.Table.ip206028 to 0x2061b0 return 0x20602d with [h.slot]
  all_goals try (first
    | (rw [h.slot]; exact SlotModel.ProcRecovery.Table.Stack.store h)
    | exact SlotModel.ProcRecovery.Table.Stack.store h
    | (rw [h.slot]; omega)
    | omega)
  apply SCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,h.low,h.high,d.afterSp,d.fits,by omega,by omega⟩,?_,?_⟩
  · simp
  · simp [Direct.word64_at]
  · simpa using r15
  · simpa using ax
  · simp [KernelObjects.ElfLoader.elfPhdrsAddr]
  · simpa [bump] using KernelObjects.ElfLoader.phdrs_byte_len ph lo hi
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c,d,e⟩ := keep
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e]
  · simp

stack_read ProcRecovery.Count.load
stack_read ProcRecovery.Count.branch
stack_read ProcRecovery.Count.run
stack_read ProcRecovery.Rd64.execve
stack_read ProcRecovery.Source.leave
stack_read ProcRecovery.Source.compare
stack_read ProcRecovery.Source.readStatus
stack_read ProcRecovery.Source.select
stack_read ProcRecovery.Source.filesystem
stack_read ProcRecovery.Source.dispatch
stack_read ProcRecovery.Source.reject
stack_read ProcRecovery.Source.ramfs
stack_read ProcRecovery.Table.finish
stack_read ProcRecovery.Table.offset
stack_read ProcRecovery.Table.entry
stack_read ProcRecovery.Table.test
stack_read ProcRecovery.Table.start
stack_read ProcRecovery.Table.afterRead
stack_read ProcRecovery.Validate.release
stack_read ProcRecovery.Validate.leave
stack_read ProcRecovery.Validate.testSize
stack_read ProcRecovery.Validate.sized
stack_read ProcRecovery.Validate.small
stack_read ProcRecovery.Validate.select
stack_read ProcRecovery.Validate.enter
stack_read ProcRecovery.Validate.ramfs
stack_read ProcRecovery.Validate.readStatus
stack_read ProcRecovery.Header.run
stack_read ProcRecovery.Header.accepted

end Kernel.Proofs.Direct.SlotModel.StackCopy
