import Kernel.Proofs.SlotStackCert
import Kernel.Proofs.NetRunPidRoute
import Kernel.Proofs.ProcRecoveryColdStack
import Kernel.Proofs.RegistryPCMxLaunch

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

section Rules
variable {n m : Nat} {x : View} {Q R : View → Prop} {pc : Addr} {op : Form}

theorem SCert.bind (h : SCert n x Q) (next : ∀ y, Q y → SCert m y R) : SCert (n+m) x R :=
  Rules.bind h next

theorem SCert.weaken (h : SCert n x Q) (f : ∀ y, Q y → R y) : SCert n x R :=
  h.bind (m := 0) fun y hy => .done (f y hy)

theorem SCert.atPc (eq : x.pc = pc) (p : SCert n ⟨pc,x.regs,x.flags,x.ram⟩ Q) : SCert n x Q := by
  rw [← eq] at p
  exact p

theorem tame_pc (skip : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (book : (fun s => mxField (op.book s)) = mxField) : Tame pc op := by
  refine ⟨skip,fun s h => ?_⟩
  have eq := congrFun book s
  unfold mxField at eq
  rw [eq]
  exact h

theorem entry_skip (k : Direct.UserCopy.Kind) :
    k.entry ≠ KernelLinkMap.pinned.execCloexecPc := by
  cases k <;> decide

end Rules

stack_read Cert.jcc32
stack_read UserCopy.Bulk.header
stack_read UserCopy.Bulk.checkResult
stack_read UserCopy.Leaf.check_large
stack_read UserCopy.Leaf.check_high

scoped macro "s_norm " "[" facts:term,* "]" : tactic => `(tactic|
  direct_regs [Form.push,Form.pushX,Form.storeImm,Form.call,
     Form.store8X,Form.store8,Form.store32,Form.store64,Form.storeImm8,Form.storeImm32,
     Form.store32X,Form.orMem64,Direct.Form.cmpMem8,
     Direct.Form.imm32X,Direct.Form.subImm8,Direct.Form.mulImm32,Direct.Form.shiftCL,
     Direct.Form.sub_value,Direct.Form.mul_value,Direct.Form.jcc32,
     Direct.Form.jump,Direct.Form.jmp8,Direct.Form.jmp32,
     Direct.Form.move,Direct.Form.imm32,Direct.Form.xor32,Direct.Form.nop,
     Direct.Form.load32,Direct.Form.add8,Direct.Form.compare8,Direct.Form.jcc,
     Direct.Form.pop,Direct.Form.ret,Direct.Form.load64,Direct.Form.shl64,
     Direct.Form.or64,Direct.Form.read8,Direct.Form.rom8,Direct.Form.nop2,Direct.Form.cmp64,
     shortReg,nopMemLen,$facts,*])

scoped macro "s_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine SCert.issue $site ?_ ?_ (fun _ => InStack.nil)
     (tame_auto $site bool_true_rfl mxField_rfl) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try s_norm [$facts,*]))

scoped macro "s_store " site:term:max " tame " t:term:max " with " "[" facts:term,* "]" :
    tactic => `(tactic|
  (refine SCert.issue $site ?_ ?_ (fun _ => ?_) $t (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try s_norm [$facts,*]))

scoped macro "in_stack " "[" facts:term,* "]" : tactic => `(tactic|
  (apply InStack.store <;> (try simp [$[$facts:term],*,BitVec.toNat_add,BitVec.toNat_sub]) <;> omega))

scoped macro "s_jcc32 " site:term:max " to " target:term:max " else " fall:term:max : tactic =>
  `(tactic| (refine Rules.jcc32 $site $target $fall (by decide +kernel) (by decide) (by decide) rfl ?_
             all_goals try s_norm []))

scoped macro "s_jcc " site:term:max " to " target:term:max " else " fall:term:max : tactic =>
  `(tactic| (refine Rules.jcc $site $target $fall (by decide +kernel) (by decide) (by decide) rfl ?_
             all_goals try s_norm []))

scoped macro "s_read " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (s_step $site with [$facts,*]
   all_goals try simp (disch := first | decide +kernel | omega) [$[$facts:term],*]))

scoped macro "s_jump " site:term:max " to " target:term:max : tactic =>
  `(tactic| (refine Rules.jump $site $target (by decide +kernel) (by decide) rfl bool_true_rfl ?_))

scoped macro "s_call " site:term:max " to " target:term:max " return " ret:term:max
    " with " "[" facts:term,* "]" : tactic =>
  `(tactic| (refine Rules.callAt $site $target $ret (by decide +kernel) (by decide) (by decide) rfl
               ?_ ?_ ?_ ?_
             all_goals try s_norm [$facts,*]))

namespace UserCopy
variable {s : Addr} {x : View}

theorem saveAtK {entry : Addr} (sites : Direct.UserCopy.SaveSites entry)
    (skip : entry ≠ KernelLinkMap.pinned.execCloexecPc) (pc : x.pc = entry)
    (sp : x.regs[4] = s + 48) (stack : Inside Workspace s 56) (lo : 0x1220000 ≤ s.toNat)
    (hi : s.toNat + 56 ≤ 0x1240000) : SCert 7 x (Direct.UserCopy.Pushed entry s x) := by
  have bound := stack.1
  have n8 : (s+8).toNat = s.toNat+8 := addr_sum _ 8 (by omega)
  have n16 : (s+16).toNat = s.toNat+16 := addr_sum _ 16 (by omega)
  have n24 : (s+24).toNat = s.toNat+24 := addr_sum _ 24 (by omega)
  have n32 : (s+32).toNat = s.toNat+32 := addr_sum _ 32 (by omega)
  have n40 : (s+40).toNat = s.toNat+40 := addr_sum _ 40 (by omega)
  apply SCert.atPc pc
  s_store (UserCopy.pushBP sites) tame (tame_pc skip mxField_rfl) with []
  · simp [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact stack.sub 40 8 (by decide)
  · in_stack [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  s_step (UserCopy.setBP sites) with []
  simp [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  s_store (UserCopy.push15 sites) tame (tame_auto (UserCopy.push15 sites) bool_true_rfl mxField_rfl)
    with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 32 8 (by decide)
  · in_stack [n32]
  s_store (UserCopy.push14 sites) tame (tame_auto (UserCopy.push14 sites) bool_true_rfl mxField_rfl)
    with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 24 8 (by decide)
  · in_stack [n24]
  s_store (UserCopy.push13 sites) tame (tame_auto (UserCopy.push13 sites) bool_true_rfl mxField_rfl)
    with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 16 8 (by decide)
  · in_stack [n16]
  s_store (UserCopy.push12 sites) tame (tame_auto (UserCopy.push12 sites) bool_true_rfl mxField_rfl)
    with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 8 8 (by decide)
  · in_stack [n8]
  s_store (UserCopy.pushBX sites) tame (tame_auto (UserCopy.pushBX sites) bool_true_rfl mxField_rfl)
    with []
  · simpa [BitVec.add_sub_cancel] using stack.sub 0 8 (by decide)
  · in_stack [BitVec.add_sub_cancel]
  apply SCert.done
  refine ⟨?_,?_,?_,?_,rfl,?_⟩
  · simp [BitVec.add_assoc]
  · simp [BitVec.add_sub_cancel]
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [Direct.UserCopy.saved,BitVec.add_sub_cancel]

theorem saveK (k : Direct.UserCopy.Kind) (pc : x.pc = k.entry) (sp : x.regs[4] = s + 48)
    (stack : Inside Workspace s 56) (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 56 ≤ 0x1240000) :
    SCert 7 x (Direct.UserCopy.Pushed k.entry s x) :=
  saveAtK (Direct.UserCopy.saveSites k) (entry_skip k) pc sp stack lo hi

end UserCopy

namespace UserCopy.Leaf
variable {s ret : Addr} {x : View}

theorem enterK (h : SlotModel.UserCopy.Leaf.Caller s ret x) (lo : 0x1220000 ≤ s.toNat)
    (hi : s.toNat + 8 ≤ 0x1240000) :
    SCert 6 x (fun y => Direct.UserCopy.Leaf.Selected s x y ∧
      y.pc = if x.regs[6].toNat < 2^32 then 0x207da9 else 0x207d13) := by
  have area : Inside Workspace s 8 := by simpa using h.stack.sub 0 8 (by decide)
  have off : x.regs[4] - 8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel _ _
  apply SCert.atPc h.pc
  s_store UserCopy.ip207d00 tame (tame_pc (by decide) mxField_rfl) with [off]
  · slot_guard [off]
  · in_stack [off]
  s_step UserCopy.ip207d01 with [off]
  s_step UserCopy.ip207d04 with [off]
  s_step UserCopy.ip207d07 with [off]
  s_step UserCopy.ip207d0b with [off]
  s_jcc32 UserCopy.ip207d0d to 0x207da9 else 0x207d13
  apply SCert.done
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩,?_⟩
  case refine_3 =>
    intro j hj keep
    simp at keep
    obtain ⟨a,_,_,b,c,_,d,_⟩ := keep
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]
  all_goals simp [Direct.UserCopy.Leaf.high,Direct.UserCopy.Leaf.savedBP]

end UserCopy.Leaf

section Leaves
variable {va stop : Addr}

theorem UserCopy.Leaf.check_leaves (m : Ram) (wr : Bool) (i : Fin 16)
    (lt : va.toNat < stop.toNat) :
    ∃ n, ∀ {s ret x}, UserCopy.Leaf.Request m wr i va stop s ret x →
      SCert n x (Direct.UserCopy.Access.Post s ret (Direct.UserCopy.Leaf.result m wr i va stop) x) := by
  unfold Direct.UserCopy.Leaf.result
  by_cases lo : va.toNat < 2^32
  · rw [ite_eq_left lo]
    obtain ⟨n,run⟩ := UserCopy.Leaf.check_large m wr i lt
    refine ⟨6 + n,?_⟩
    intro s ret x h
    have := h.hi
    refine (UserCopy.Leaf.enterK h.toCaller h.lo (by omega)).bind ?_
    intro z p
    exact run h z p.1 (p.2.trans (ite_eq_left (by rw [h.start]; exact lo)))
  rw [ite_eq_right lo]
  obtain ⟨n,run⟩ := UserCopy.Leaf.check_high m wr i lt lo
  refine ⟨6 + n,?_⟩
  intro s ret x h
  have := h.hi
  refine (UserCopy.Leaf.enterK h.toCaller h.lo (by omega)).bind ?_
  intro z p
  exact run h z p.1 (p.2.trans (ite_eq_right (by rw [h.start]; exact lo)))

end Leaves

namespace UserCopy.Bulk
variable {s ret : Addr} {x y : View} {wr : Bool} {i : Fin 16}

theorem enterK (h : SlotModel.UserCopy.Bulk.Caller wr s ret x) (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 80 ≤ 0x1240000) :
    SCert 13 x (Direct.UserCopy.Bulk.Entry wr s x) := by
  have sp : x.regs[4] = s+24+48 := by simpa [BitVec.add_assoc] using h.sp
  have bound := h.stack.1
  have nat : (s+24).toNat = s.toNat+24 := addr_sum s 24 (by omega)
  exact (UserCopy.saveK (Direct.UserCopy.Bulk.kind wr) h.pc sp h.upper (by omega) (by omega)).bind fun _ p =>
    UserCopy.Bulk.header p

theorem addK (stack : Inside Workspace s 80) (e : Direct.UserCopy.Bulk.Entry wr s x y) (ne : x.regs[1] ≠ 0)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 80 ≤ 0x1240000) : SCert 4 y (Direct.UserCopy.Bulk.Added wr s x) := by
  have area : Inside Workspace (s+16) 8 := stack.sub 16 8 (by decide)
  have pc := e.pc.trans (ite_eq_right ne)
  have dest : y.regs[5]+0xffffffffffffffd0#64 = s+16 := by rw [e.bp]; simp [BitVec.add_assoc]
  apply SCert.atPc pc
  cases wr
  case' false =>
    s_step UserCopy.Bulk.ip20598f with []
    s_store UserCopy.Bulk.ip205992 tame (tame_auto UserCopy.Bulk.ip205992 bool_true_rfl mxField_rfl)
      with [dest]
    · slot_guard [dest]
    · in_stack [dest]
    s_step UserCopy.Bulk.ip20599a with [dest,e.src,e.bx]
    s_jcc32 UserCopy.Bulk.ip20599d to 0x205a5f else 0x2059a3
  case' true =>
    s_step UserCopy.Bulk.ip205baf with []
    s_store UserCopy.Bulk.ip205bb2 tame (tame_auto UserCopy.Bulk.ip205bb2 bool_true_rfl mxField_rfl)
      with [dest]
    · slot_guard [dest]
    · in_stack [dest]
    s_step UserCopy.Bulk.ip205bba with [dest,e.dst,e.bx]
    s_jcc32 UserCopy.Bulk.ip205bbd to 0x205c8f else 0x205bc3
  all_goals
    apply SCert.done
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
    all_goals simp [e.sp,e.bp,e.proc,e.bx,e.src,e.dst,Direct.UserCopy.Bulk.carry,Direct.UserCopy.Bulk.user,Direct.UserCopy.Bulk.exitPC,Direct.UserCopy.Bulk.checkPC,e.mem,Direct.UserCopy.Bulk.fault]

theorem setupK (stack : Inside Workspace s 80) (pc : y.pc = Direct.UserCopy.Bulk.setupPC wr)
    (c : Direct.UserCopy.Bulk.CoreRegs s x y) (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 80 ≤ 0x1240000) :
    SCert 8 y (Direct.UserCopy.Bulk.Setup wr s x y) := by
  have a : Inside Workspace (s+12) 4 := stack.sub 12 4 (by decide)
  have b : Inside Workspace (s+16) 8 := stack.sub 16 8 (by decide)
  have ix : y.regs[5]+0xffffffffffffffcc#64 = s+12 := by rw [c.bp]; simp [BitVec.add_assoc]
  have rc : y.regs[5]+0xffffffffffffffd0#64 = s+16 := by rw [c.bp]; simp [BitVec.add_assoc]
  apply SCert.atPc pc
  cases wr
  case' false =>
    s_step UserCopy.ip2059d3 with []
    s_step UserCopy.ip2059d8 with [ix,rc,c.proc,UserMap.sub64,Form.sub_value]
    s_step UserCopy.ip2059db with [ix,rc,c.proc]
    s_step UserCopy.ip2059df with [UserMap.imul32Imm32,Form.mul_value]
    s_store UserCopy.ip2059e5 tame (tame_auto UserCopy.ip2059e5 bool_true_rfl mxField_rfl)
      with [ix,rc]
    · slot_guard [ix,rc]
    · in_stack [ix]
    s_step UserCopy.ip2059e8 with []
    s_store UserCopy.ip2059ea tame (tame_auto UserCopy.ip2059ea bool_true_rfl mxField_rfl)
      with [ix,rc]
    · slot_guard [ix,rc]
    · in_stack [rc]
    s_jump UserCopy.ip2059ee to 0x2059f5
  case' true =>
    s_step UserCopy.ip205bf6 with []
    s_step UserCopy.ip205bfb with [ix,rc,c.proc,UserMap.sub64,Form.sub_value]
    s_step UserCopy.ip205bfe with [ix,rc,c.proc]
    s_step UserCopy.ip205c02 with [UserMap.imul32Imm32,Form.mul_value]
    s_store UserCopy.ip205c08 tame (tame_auto UserCopy.ip205c08 bool_true_rfl mxField_rfl)
      with [ix,rc]
    · slot_guard [ix,rc]
    · in_stack [ix]
    s_step UserCopy.ip205c0b with []
    s_store UserCopy.ip205c0d tame (tame_auto UserCopy.ip205c0d bool_true_rfl mxField_rfl)
      with [ix,rc]
    · slot_guard [ix,rc]
    · in_stack [rc]
    s_jump UserCopy.ip205c11 to 0x205c25
  all_goals
    apply SCert.done
    refine ⟨⟨?_,?_,?_,?_,?_⟩,rfl,?_⟩
    all_goals simp [c.sp,c.bp,c.bx,c.src,c.dst,Direct.UserCopy.Bulk.init,KernelObjects.Proc.slotOf]

theorem checkCallK (a : Direct.UserCopy.Bulk.Added wr s x y) (proc : x.regs[7] = Transport.proc .pinned i)
    (fit : (Direct.UserCopy.Bulk.user wr x).toNat + x.regs[1].toNat < 2^64)
    (stack : Inside Workspace (s-8) 8) (lo : 0x1220000 ≤ (s-8).toNat)
    (hi : (s-8).toNat + 8 ≤ 0x1240000) : SCert 10 y (Direct.UserCopy.Bulk.Called wr i s x) := by
  have pc := a.pc.trans (ite_eq_right (Nat.not_le.mpr fit))
  have slot : ((bump i.val).setWidth 32).setWidth 64 = bump i.val := by
    apply BitVec.eq_of_toNat_eq
    simp only [bump,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  apply SCert.atPc pc
  cases wr
  case' false =>
    s_step UserCopy.ip2059a3 with []
    s_step UserCopy.ip2059a8 with []
    s_step UserCopy.ip2059ab with [a.proc,proc,UserMap.sub64,Form.sub_value]
    s_step UserCopy.ip2059ae with [a.proc,proc]
    s_step UserCopy.ip2059b2 with [UserMap.imul32Imm32,Form.mul_value,UserMap.proc_slot32,slot]
    s_step UserCopy.ip2059b8 with []
    s_step UserCopy.ip2059bb with [UserMap.proc_slot32,slot]
    s_step UserCopy.ip2059bd with []
    s_step UserCopy.ip2059c0 with []
    s_call UserCopy.ip2059c2 to 0x207d00 return 0x2059c7 with [a.sp]
    · slot_guard [a.sp]
    · simpa [a.sp] using lo
    · simpa [a.sp] using hi
  case' true =>
    s_step UserCopy.ip205bc3 with []
    s_step UserCopy.ip205bc8 with []
    s_step UserCopy.ip205bcb with [a.proc,proc,UserMap.sub64,Form.sub_value]
    s_step UserCopy.ip205bce with [a.proc,proc]
    s_step UserCopy.ip205bd2 with [UserMap.imul32Imm32,Form.mul_value,UserMap.proc_slot32,slot]
    s_step UserCopy.ip205bd8 with []
    s_step UserCopy.ip205bdb with [UserMap.proc_slot32,slot]
    s_step UserCopy.ip205bdd with []
    s_step UserCopy.ip205be0 with []
    s_call UserCopy.ip205be5 to 0x207d00 return 0x205bea with [a.sp]
    · slot_guard [a.sp]
    · simpa [a.sp] using lo
    · simpa [a.sp] using hi
  all_goals
    apply SCert.done
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp [a.bp,a.src,a.dst,a.bx,a.upper,a.mem,a.proc,
      Direct.UserCopy.Bulk.resumePC,Direct.UserCopy.Bulk.user,proc,bump]

end UserCopy.Bulk

section Preflight
variable {m : Ram} {wr : Bool} {i : Fin 16} {va len s ret v : Addr} {x y z u : View}

theorem UserCopy.Bulk.preflight (m : Ram) (wr : Bool) (i : Fin 16) (ne : len ≠ 0)
    (fit : va.toNat + len.toNat < 2^64) :
    ∃ n, ∀ {s ret x}, UserCopy.Bulk.Request m wr i va len s ret x →
      SCert n x (Direct.UserCopy.Bulk.Preflight wr s ret (Direct.UserCopy.Leaf.result m wr i va (va+len)) x) := by
  obtain ⟨n,check⟩ := UserCopy.Leaf.check_leaves m wr i
    (Kernel.Proofs.Direct.UserCopy.Access.nonempty ne fit)
  refine ⟨13 + (4 + (10 + (n + 3))),?_⟩
  intro s ret x h
  have lower := h.lower
  have lo := h.lo
  have hi := h.hi
  refine (UserCopy.Bulk.enterK h.toCaller (by omega) (by omega)).bind ?_
  intro y e
  refine (UserCopy.Bulk.addK h.stack e (by rw [h.size]; exact ne) (by omega) (by omega)).bind ?_
  intro z a
  refine (UserCopy.Bulk.checkCallK a h.procArg (by rw [h.start,h.size]; exact fit) h.callArea
    (by omega) (by omega)).bind ?_
  intro u c
  refine (check (h.leaf c)).bind ?_
  intro t r
  exact (UserCopy.Bulk.checkResult c r).weaken fun _ q => SlotModel.UserCopy.Bulk.Checked.returned h c r q

theorem UserCopy.Bulk.Preflight.start (h : UserCopy.Bulk.Request m wr i va len s ret x)
    (p : Direct.UserCopy.Bulk.Preflight wr s ret 0 x y) :
    SCert 8 y (Direct.UserCopy.Bulk.Ready wr i s ret x) := by
  have sub := h.lower.1
  have lo := h.lo
  have hi := h.hi
  have off : (s+12).toNat = s.toNat+12 := addr_sum _ 12 (by omega)
  have endpt : (s+24).toNat = s.toNat+24 := addr_sum _ 24 (by omega)
  refine (UserCopy.Bulk.setupK h.stack (p.pc.trans (ite_eq_left rfl)) p.toCoreRegs
    (by omega) (by omega)).weaken ?_
  intro z q
  refine ⟨q.toCursors,q.pc,?_,?_,?_,?_⟩
  · rw [q.mem,h.procArg]
    exact UserCopy.Bulk.init_slot h.stack
  · rw [q.mem,Direct.UserCopy.Bulk.init,word64_at]; rfl
  · rw [q.mem]
    apply SlotModel.UserCopy.Words.frame p.words h.toCaller.upper
    refine UserCopy.Bulk.init_frame h.stack (Frame.refl _) ?_
    intro a ha
    unfold Window at *
    omega
  · rw [q.mem]
    refine UserCopy.Bulk.init_frame h.stack p.frame ?_
    intro a ha
    unfold Direct.UserCopy.Bulk.scratch Window at ha
    unfold Window
    omega

end Preflight

stack_read UserCopy.Bulk.accepted
end Kernel.Proofs.Direct.SlotModel.StackCopy
