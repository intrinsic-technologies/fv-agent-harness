import Kernel.Proofs.SlotStackBulk

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

stack_read UserCopy.Bulk.Preflight.reject

section
variable {s ret : Addr} {x : View} {wr : Bool}

theorem UserCopy.Bulk.overflowK (h : SlotModel.UserCopy.Bulk.Caller wr s ret x)
    (wrap : 2^64 ≤ (Direct.UserCopy.Bulk.user wr x).toNat + x.regs[1].toNat)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 80 ≤ 0x1240000) :
    SCert 26 x (fun z => z.pc = ret ∧ z.regs[4] = s+80 ∧ z.regs[0] = 0xfffffffffffffff2 ∧
      z.regs[3] = x.regs[3] ∧ z.regs[5] = x.regs[5] ∧ z.regs[12] = x.regs[12] ∧
      z.regs[13] = x.regs[13] ∧ z.regs[14] = x.regs[14] ∧ z.regs[15] = x.regs[15] ∧
      Frame (fun p => ¬ Window s.toNat 72 p) x.ram z.ram) := by
  have ne : x.regs[1] ≠ 0 := by
    intro eq
    rw [eq] at wrap
    have := (Direct.UserCopy.Bulk.user wr x).isLt
    simp at wrap
    omega
  refine SCert.bind (m := 13) (UserCopy.Bulk.enterK h lo hi) ?_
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

end

section
variable {m : Ram} {wr : Bool} {i : Fin 16} {va len s ret v : Addr} {x y z : View}

theorem UserCopy.Bulk.rejected (bad : Direct.UserCopy.Access.result m wr i va len ≠ 0) :
    ∃ n, ∀ {s ret x}, SlotModel.UserCopy.Bulk.Request m wr i va len s ret x →
      SCert n x (Direct.UserCopy.Bulk.Post (fun _ => False) s ret Direct.UserCopy.Leaf.fault x) := by
  by_cases ne : len = 0
  · exact (bad (by rw [Direct.UserCopy.Access.result,ite_eq_left ne])).elim
  by_cases wrap : 2^64 ≤ va.toNat + len.toNat
  · refine ⟨26,?_⟩
    intro s ret x h
    have lo := h.lo
    have hi := h.hi
    refine (UserCopy.Bulk.overflowK h.toCaller (by rw [h.start,h.size]; exact wrap)
      (by omega) (by omega)).weaken ?_
    rintro z ⟨pc,sp,ax,bx,bp,r12,r13,r14,r15,fr⟩
    exact ⟨pc,sp,ax,bx,bp,r12,r13,r14,r15,SlotModel.UserCopy.Bulk.Request.extend h fr⟩
  rw [Direct.UserCopy.Access.result,ite_eq_right ne,ite_eq_right wrap] at bad
  obtain ⟨n,run⟩ := UserCopy.Bulk.preflight m wr i ne (Nat.lt_of_not_ge wrap)
  refine ⟨n+9,?_⟩
  intro s ret x h
  exact (run h).bind fun _ p => UserCopy.Bulk.Preflight.reject h.toCaller p bad

theorem UserCopy.Bulk.rejectedTame (bad : Direct.UserCopy.Access.result m wr i va len ≠ 0) :
    ∃ n, ∀ {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {s ret x},
      SlotModel.UserCopy.Bulk.Request m wr i va len s ret x → (∀ p, K p → ¬ KStack p) →
      HighCert.ATrackT C K D J n x
        (Direct.UserCopy.Bulk.Post (fun _ => False) s ret Direct.UserCopy.Leaf.fault x) := by
  obtain ⟨n,run⟩ := UserCopy.Bulk.rejected bad
  exact ⟨n,fun h kfree => HighCert.ATrackT.ofStack (run h) kfree⟩

end
end Kernel.Proofs.Direct.SlotModel.StackCopy
