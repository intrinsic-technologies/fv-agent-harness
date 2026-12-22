import Kernel.Proofs.SlotStackPublicCopy

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def UserCopy.afterPush (x : View) (sample : Sample) : View :=
  ((Form.push 0x55).eval x sample).apply x

namespace UserCopy
variable {s : Addr} {x : View}

theorem saveRestK {entry : Addr} (sites : Direct.UserCopy.SaveSites entry) (pc : x.pc = entry)
    (sp : x.regs[4] = s + 48) (stack : Inside Workspace s 56) (lo : 0x1220000 ≤ s.toNat)
    (hi : s.toNat + 56 ≤ 0x1240000) (sample : Sample) :
    SCert 6 (UserCopy.afterPush x sample) (Direct.UserCopy.Pushed entry s x) := by
  have bound := stack.1
  have n8 : (s+8).toNat = s.toNat+8 := addr_sum _ 8 (by omega)
  have n16 : (s+16).toNat = s.toNat+16 := addr_sum _ 16 (by omega)
  have n24 : (s+24).toNat = s.toNat+24 := addr_sum _ 24 (by omega)
  have n32 : (s+32).toNat = s.toNat+32 := addr_sum _ 32 (by omega)
  obtain ⟨xpc,xregs,xflags,xram⟩ := x
  simp only at pc sp
  subst xpc
  unfold UserCopy.afterPush
  s_norm []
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

theorem saveRestKind (k : Direct.UserCopy.Kind) (pc : x.pc = k.entry) (sp : x.regs[4] = s + 48)
    (stack : Inside Workspace s 56) (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 56 ≤ 0x1240000)
    (sample : Sample) :
    SCert 6 (UserCopy.afterPush x sample) (Direct.UserCopy.Pushed k.entry s x) :=
  saveRestK (Direct.UserCopy.saveSites k) pc sp stack lo hi sample

end UserCopy

namespace UserCopy.Bulk
variable {s ret : Addr} {x : View} {wr : Bool}

theorem enterRestK (h : SlotModel.UserCopy.Bulk.Caller wr s ret x) (lo : 0x1220000 ≤ s.toNat)
    (hi : s.toNat + 80 ≤ 0x1240000) (sample : Sample) :
    SCert 12 (UserCopy.afterPush x sample) (Direct.UserCopy.Bulk.Entry wr s x) := by
  have sp : x.regs[4] = s+24+48 := by simpa [BitVec.add_assoc] using h.sp
  have bound := h.stack.1
  have nat : (s+24).toNat = s.toNat+24 := addr_sum s 24 (by omega)
  exact (UserCopy.saveRestKind (Direct.UserCopy.Bulk.kind wr) h.pc sp h.upper (by omega) (by omega)
    sample).bind fun _ p => UserCopy.Bulk.header p

theorem zeroRestK (h : SlotModel.UserCopy.Bulk.Caller wr s ret x) (empty : x.regs[1] = 0)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 80 ≤ 0x1240000) (sample : Sample) :
    SCert 31 (UserCopy.afterPush x sample) (fun z => z.pc = ret ∧ z.regs[4] = s+80 ∧
      z.regs[0] = 0 ∧
      z.regs[3] = x.regs[3] ∧ z.regs[5] = x.regs[5] ∧ z.regs[12] = x.regs[12] ∧
      z.regs[13] = x.regs[13] ∧ z.regs[14] = x.regs[14] ∧ z.regs[15] = x.regs[15] ∧
      Frame (fun p => ¬ Window s.toNat 72 p) x.ram z.ram) := by
  have b := h.stack.1
  have o1 : (s+12).toNat = s.toNat+12 := addr_sum _ 12 (by omega)
  have o2 : (s+24).toNat = s.toNat+24 := addr_sum _ 24 (by omega)
  refine SCert.bind (m := 19) (UserCopy.Bulk.enterRestK h lo hi sample) ?_
  intro u e
  refine SCert.bind (m := 11)
    (UserCopy.Bulk.setupK h.stack (e.pc.trans (ite_eq_left empty)) e.toCoreRegs lo hi) ?_
  intro v r
  refine SCert.bind (m := 9) (UserCopy.Bulk.test r.pc r.toCursors) ?_
  intro y t
  have pc := t.pc.trans (ite_eq_left empty)
  have get : memLoad y.ram (s+16) 64 = 0 := by
    rw [t.mem,r.mem,Direct.UserCopy.Bulk.init,word64_at]; rfl
  have words : Direct.UserCopy.Words (s+24) ret x y.ram := by
    rw [t.mem,r.mem,e.mem]
    apply SlotModel.UserCopy.Words.frame h.words h.upper
    apply SlotModel.UserCopy.Bulk.init_frame h.stack (Frame.refl _)
    intro p hp
    unfold Window at *
    omega
  refine (UserCopy.Bulk.finish h pc t.sp t.bp get words).weaken ?_
  intro z a
  refine ⟨a.pc,a.sp,a.result,a.bx,a.bp,a.r12,a.r13,a.r14,a.r15,?_⟩
  rw [a.mem,t.mem,r.mem,e.mem]
  refine SlotModel.UserCopy.Bulk.init_frame h.stack
    ((SlotModel.UserCopy.saved_frame h.upper x).mono ?_) ?_
  all_goals
    intro p hp
    unfold Window at *
    omega

theorem overflowRestK (h : SlotModel.UserCopy.Bulk.Caller wr s ret x)
    (wrap : 2^64 ≤ (Direct.UserCopy.Bulk.user wr x).toNat + x.regs[1].toNat)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 80 ≤ 0x1240000) (sample : Sample) :
    SCert 25 (UserCopy.afterPush x sample) (fun z => z.pc = ret ∧ z.regs[4] = s+80 ∧
      z.regs[0] = 0xfffffffffffffff2 ∧
      z.regs[3] = x.regs[3] ∧ z.regs[5] = x.regs[5] ∧ z.regs[12] = x.regs[12] ∧
      z.regs[13] = x.regs[13] ∧ z.regs[14] = x.regs[14] ∧ z.regs[15] = x.regs[15] ∧
      Frame (fun p => ¬ Window s.toNat 72 p) x.ram z.ram) := by
  have ne : x.regs[1] ≠ 0 := by
    intro eq
    rw [eq] at wrap
    have := (Direct.UserCopy.Bulk.user wr x).isLt
    simp at wrap
    omega
  refine SCert.bind (m := 13) (UserCopy.Bulk.enterRestK h lo hi sample) ?_
  intro u e
  refine SCert.bind (m := 9) (UserCopy.Bulk.addK h.stack e ne lo hi) ?_
  intro v a
  have pc := a.pc.trans (ite_eq_left wrap)
  have get : memLoad v.ram (s+16) 64 = 0xfffffffffffffff2 := by
    rw [a.mem,Direct.UserCopy.Bulk.fault,word64_at]; rfl
  have words : Direct.UserCopy.Words (s+24) ret x v.ram :=
    a.mem.symm ▸ SlotModel.UserCopy.Bulk.fault_words h
  refine (UserCopy.Bulk.finish h pc a.sp a.bp get words).weaken ?_
  intro y r
  refine ⟨r.pc,r.sp,r.result,r.bx,r.bp,r.r12,r.r13,r.r14,r.r15,?_⟩
  rw [r.mem,a.mem]
  exact SlotModel.UserCopy.Bulk.fault_frame h

end UserCopy.Bulk

section
variable {m : Ram} {wr : Bool} {i : Fin 16} {va len s ret v : Addr} {x y z u : View}

theorem UserCopy.Bulk.emptyRest (ne : len = 0)
    (h : SlotModel.UserCopy.Bulk.Request m wr i va len s ret x) (sample : Sample) :
    SCert 31 (UserCopy.afterPush x sample) (Direct.UserCopy.Bulk.Post (fun _ => False) s ret 0 x) := by
  have lo := h.lo
  have hi := h.hi
  refine (UserCopy.Bulk.zeroRestK h.toCaller (h.size.trans ne) (by omega) (by omega) sample).weaken ?_
  rintro z ⟨pc,sp,ax,bx,bp,r12,r13,r14,r15,fr⟩
  exact ⟨pc,sp,ax,bx,bp,r12,r13,r14,r15,SlotModel.UserCopy.Bulk.Request.extend h fr⟩

theorem UserCopy.Bulk.preflightRest (m : Ram) (wr : Bool) (i : Fin 16) (ne : len ≠ 0)
    (fit : va.toNat + len.toNat < 2^64) :
    ∃ n, ∀ {s ret x}, UserCopy.Bulk.Request m wr i va len s ret x → ∀ sample,
      SCert n (UserCopy.afterPush x sample)
        (Direct.UserCopy.Bulk.Preflight wr s ret (Direct.UserCopy.Leaf.result m wr i va (va+len)) x) := by
  obtain ⟨n,check⟩ := UserCopy.Leaf.check_leaves m wr i
    (Kernel.Proofs.Direct.UserCopy.Access.nonempty ne fit)
  refine ⟨12 + (4 + (10 + (n + 3))),?_⟩
  intro s ret x h sample
  have lower := h.lower
  have lo := h.lo
  have hi := h.hi
  refine (UserCopy.Bulk.enterRestK h.toCaller (by omega) (by omega) sample).bind ?_
  intro y e
  refine (UserCopy.Bulk.addK h.stack e (by rw [h.size]; exact ne) (by omega) (by omega)).bind ?_
  intro z a
  refine (UserCopy.Bulk.checkCallK a h.procArg (by rw [h.start,h.size]; exact fit) h.callArea
    (by omega) (by omega)).bind ?_
  intro u c
  refine (check (h.leaf c)).bind ?_
  intro t r
  exact (UserCopy.Bulk.checkResult c r).weaken fun _ q => SlotModel.UserCopy.Bulk.Checked.returned h c r q

theorem UserCopy.Bulk.rejectedRest (bad : Direct.UserCopy.Access.result m wr i va len ≠ 0) :
    ∃ n, ∀ {s ret x}, SlotModel.UserCopy.Bulk.Request m wr i va len s ret x → ∀ sample,
      SCert n (UserCopy.afterPush x sample)
        (Direct.UserCopy.Bulk.Post (fun _ => False) s ret Direct.UserCopy.Leaf.fault x) := by
  by_cases ne : len = 0
  · exact (bad (by rw [Direct.UserCopy.Access.result,ite_eq_left ne])).elim
  by_cases wrap : 2^64 ≤ va.toNat + len.toNat
  · refine ⟨25,?_⟩
    intro s ret x h sample
    have lo := h.lo
    have hi := h.hi
    refine (UserCopy.Bulk.overflowRestK h.toCaller (by rw [h.start,h.size]; exact wrap)
      (by omega) (by omega) sample).weaken ?_
    rintro z ⟨pc,sp,ax,bx,bp,r12,r13,r14,r15,fr⟩
    exact ⟨pc,sp,ax,bx,bp,r12,r13,r14,r15,SlotModel.UserCopy.Bulk.Request.extend h fr⟩
  rw [Direct.UserCopy.Access.result,ite_eq_right ne,ite_eq_right wrap] at bad
  obtain ⟨n,run⟩ := UserCopy.Bulk.preflightRest m wr i ne (Nat.lt_of_not_ge wrap)
  refine ⟨n+9,?_⟩
  intro s ret x h sample
  exact (run h sample).bind fun _ p => UserCopy.Bulk.Preflight.reject h.toCaller p bad

theorem UserCopy.Bulk.acceptedRest (ne : len ≠ 0)
    (good : Direct.UserCopy.Access.result m wr i va len = 0) :
    va.toNat + len.toNat < 2^64 ∧ Direct.UserCopy.Leaf.Allowed m wr i va (va+len) ∧
      ∃ n, ∀ {s ret x}, SlotModel.UserCopy.Bulk.Request m wr i va len s ret x → ∀ sample,
        SCert n (UserCopy.afterPush x sample) (Direct.UserCopy.Bulk.Ready wr i s ret x) := by
  by_cases wrap : 2^64 ≤ va.toNat + len.toNat
  · rw [Direct.UserCopy.Access.result,ite_eq_right ne,ite_eq_left wrap] at good
    exact ((show Direct.UserCopy.Leaf.fault ≠ 0 by decide) good).elim
  rw [Direct.UserCopy.Access.result,ite_eq_right ne,ite_eq_right wrap] at good
  have fit := Nat.lt_of_not_ge wrap
  obtain ⟨n,run⟩ := UserCopy.Bulk.preflightRest m wr i ne fit
  refine ⟨fit,?_,n+8,?_⟩
  · apply Classical.byContradiction; intro bad
    rw [Direct.UserCopy.Leaf.result_eq m wr i (Direct.UserCopy.Access.nonempty ne fit),
      ite_eq_right bad] at good
    exact (show Direct.UserCopy.Leaf.fault ≠ 0 by decide) good
  intro s ret x h sample
  refine (run h sample).bind ?_
  intro y p
  rw [good] at p
  exact UserCopy.Bulk.Preflight.start h p

end

section
variable {w : InitialWorld} {m : Ram} {wr : Bool} {i : Fin 16} {va len : Addr}

theorem UserCopy.Bulk.successRestTameP (hw : valid w) (ne : len ≠ 0)
    (good : Direct.UserCopy.Access.result m wr i va len = 0) :
    ∃ n, ∀ {C K D J k q s ret x}, SlotModel.UserCopy.Bulk.Request m wr i va len s ret x →
      Direct.UserCopy.Bulk.user (!wr) x = k →
      Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable D wr i k q len s x.ram →
      (∀ a v, Direct.UserCopy.Bulk.journal wr x.ram i va q len.toNat a v → J a v) →
      (C → i ≠ 0) →
      (C → ∀ n, n < len.toNat → ¬ Kernel.Spec.PageTable.privatePage.contains (q + bump n)) →
      (∀ p, K p → ¬ KStack p) → (∀ p, K p → p.toNat < 2^32) →
      (∀ n, n < len.toNat → ¬ K (q + bump n)) → HighCert.OffKey w q len.toNat → ∀ sample,
      HighCert.ATrackTP w C K D J n (UserCopy.afterPush x sample)
        (Direct.UserCopy.Bulk.Success wr i va q len s ret x) := by
  obtain ⟨fit,allowed,n,pre⟩ := UserCopy.Bulk.acceptedRest ne good
  have span : Direct.UserCopy.Bulk.Span m wr i va len := ⟨fit,allowed⟩
  obtain ⟨t,run⟩ := UserCopy.Bulk.loopTameP hw span len.toNat (Nat.zero_le _) (by omega)
  refine ⟨n+t,?_⟩
  intro C K D J k q s ret x h arg b record slot offK kfree klow keepK keyQ sample
  refine (HighCert.ATrackTP.ofStack (pre h sample) kfree).bind ?_
  intro y ready
  exact run h b record slot offK kfree klow keepK keyQ
    (Direct.UserCopy.Bulk.Progress.first ready h.start arg h.size)

theorem UserCopy.Bulk.copyRestTameP (hw : valid w) (m : Ram) (wr : Bool) (i : Fin 16)
    (va len : Addr) :
    ∃ n, ∀ {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {q s ret x},
      SlotModel.UserCopy.Bulk.Request m wr i va len s ret x →
      (len ≠ 0 → Direct.UserCopy.Access.result m wr i va len = 0 →
        Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable D wr i
          (Direct.UserCopy.Bulk.user (!wr) x) q len s x.ram) →
      (len ≠ 0 → Direct.UserCopy.Access.result m wr i va len = 0 →
        ∀ a v, Direct.UserCopy.Bulk.journal wr x.ram i va q len.toNat a v → J a v) →
      (C → i ≠ 0) →
      (C → ∀ n, n < len.toNat → ¬ Kernel.Spec.PageTable.privatePage.contains (q + bump n)) →
      (∀ p, K p → ¬ KStack p) → (∀ p, K p → p.toNat < 2^32) →
      (∀ n, n < len.toNat → ¬ K (q + bump n)) →
      (len ≠ 0 → Direct.UserCopy.Access.result m wr i va len = 0 → HighCert.OffKey w q len.toNat) →
      ∀ sample, HighCert.ATrackTP w C K D J n (UserCopy.afterPush x sample)
        (Direct.UserCopy.Bulk.Result wr i va q len s ret x) := by
  by_cases ne : len = 0
  · refine ⟨31,?_⟩
    intro C K D J q s ret x h _ _ _ _ kfree _ _ _ sample
    exact HighCert.ATrackTP.ofStack ((UserCopy.Bulk.emptyRest ne h sample).weaken fun _ p =>
      Direct.UserCopy.Bulk.Post.noCopy p
        (by rw [Direct.UserCopy.Access.result,ite_eq_left ne]) (.inl ne)) kfree
  by_cases good : Direct.UserCopy.Access.result m wr i va len = 0
  · obtain ⟨n,run⟩ := UserCopy.Bulk.successRestTameP hw ne good
    refine ⟨n,?_⟩
    intro C K D J q s ret x h b log slot offK kfree klow keepK keyQ sample
    have eq := (Direct.UserCopy.Access.result_frame h.frame wr va len).trans good
    exact (run h rfl (b ne good) (log ne good) slot offK kfree klow keepK (keyQ ne good)
      sample).weaken fun _ p => Direct.UserCopy.Bulk.Success.complete p eq ne
  obtain ⟨n,run⟩ := UserCopy.Bulk.rejectedRest good
  refine ⟨n,?_⟩
  intro C K D J q s ret x h _ _ _ _ kfree _ _ _ sample
  have eq := (Direct.UserCopy.Access.result_frame h.frame wr va len).trans
    ((Direct.UserCopy.Access.result_cases m wr i va len).resolve_left good)
  exact HighCert.ATrackTP.ofStack ((run h sample).weaken fun _ p =>
    Direct.UserCopy.Bulk.Post.noCopy p eq (.inr (by decide))) kfree

end
end Kernel.Proofs.Direct.SlotModel.StackCopy
