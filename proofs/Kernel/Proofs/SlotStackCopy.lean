import Kernel.Proofs.SlotStackReject
import Kernel.Proofs.UserCopyRunComplete

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

section
variable {s ret : Addr} {x : View} {wr : Bool}

theorem UserCopy.Bulk.zeroK (h : SlotModel.UserCopy.Bulk.Caller wr s ret x) (empty : x.regs[1] = 0)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 80 ≤ 0x1240000) :
    SCert 32 x (fun z => z.pc = ret ∧ z.regs[4] = s+80 ∧ z.regs[0] = 0 ∧
      z.regs[3] = x.regs[3] ∧ z.regs[5] = x.regs[5] ∧ z.regs[12] = x.regs[12] ∧
      z.regs[13] = x.regs[13] ∧ z.regs[14] = x.regs[14] ∧ z.regs[15] = x.regs[15] ∧
      Frame (fun p => ¬ Window s.toNat 72 p) x.ram z.ram) := by
  have b := h.stack.1
  have o1 : (s+12).toNat = s.toNat+12 := addr_sum _ 12 (by omega)
  have o2 : (s+24).toNat = s.toNat+24 := addr_sum _ 24 (by omega)
  refine SCert.bind (m := 19) (UserCopy.Bulk.enterK h lo hi) ?_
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

end

section
variable {m : Ram} {wr : Bool} {i : Fin 16} {va len s ret v : Addr} {x y z : View}

theorem UserCopy.Bulk.empty (ne : len = 0) (h : SlotModel.UserCopy.Bulk.Request m wr i va len s ret x) :
    SCert 32 x (Direct.UserCopy.Bulk.Post (fun _ => False) s ret 0 x) := by
  have lo := h.lo
  have hi := h.hi
  refine (UserCopy.Bulk.zeroK h.toCaller (h.size.trans ne) (by omega) (by omega)).weaken ?_
  rintro z ⟨pc,sp,ax,bx,bp,r12,r13,r14,r15,fr⟩
  exact ⟨pc,sp,ax,bx,bp,r12,r13,r14,r15,SlotModel.UserCopy.Bulk.Request.extend h fr⟩

end

section
variable {m : Ram} {wr : Bool} {i : Fin 16} {va len : Addr}

theorem UserCopy.Bulk.copyTame (m : Ram) (wr : Bool) (i : Fin 16) (va len : Addr) :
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
      HighCert.ATrackT C K D J n x (Direct.UserCopy.Bulk.Result wr i va q len s ret x) := by
  by_cases ne : len = 0
  · refine ⟨32,?_⟩
    intro C K D J q s ret x h _ _ _ _ kfree _ _
    exact HighCert.ATrackT.ofStack ((UserCopy.Bulk.empty ne h).weaken fun _ p =>
      Direct.UserCopy.Bulk.Post.noCopy p
        (by rw [Direct.UserCopy.Access.result,ite_eq_left ne]) (.inl ne)) kfree
  by_cases good : Direct.UserCopy.Access.result m wr i va len = 0
  · obtain ⟨n,run⟩ := UserCopy.Bulk.successTame ne good
    refine ⟨n,?_⟩
    intro C K D J q s ret x h b log slot offK kfree klow keepK
    have eq := (Direct.UserCopy.Access.result_frame h.frame wr va len).trans good
    exact (run h rfl (b ne good) (log ne good) slot offK kfree klow keepK).weaken fun _ p =>
      Direct.UserCopy.Bulk.Success.complete p eq ne
  obtain ⟨n,run⟩ := UserCopy.Bulk.rejectedTame good
  refine ⟨n,?_⟩
  intro C K D J q s ret x h _ _ _ _ kfree _ _
  have eq := (Direct.UserCopy.Access.result_frame h.frame wr va len).trans
    ((Direct.UserCopy.Access.result_cases m wr i va len).resolve_left good)
  exact (run h kfree).weaken fun _ p => Direct.UserCopy.Bulk.Post.noCopy p eq (.inr (by decide))

end
end Kernel.Proofs.Direct.SlotModel.StackCopy
