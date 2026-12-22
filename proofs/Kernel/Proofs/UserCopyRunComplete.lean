import Kernel.Proofs.UserCopyRunSuccess

namespace Kernel.Proofs.Direct.UserCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {m r : Ram} {i : Fin 16} {wr : Bool} {va len k q s ret v : Addr}
variable {x y : View}

theorem Access.result_cases (m : Ram) (wr : Bool) (i : Fin 16) (va len : Addr) :
    Access.result m wr i va len = 0 ∨ Access.result m wr i va len = Leaf.fault := by
  unfold Access.result
  by_cases ne : len = 0
  · exact .inl (ite_eq_left ne)
  rw [ite_eq_right ne]
  by_cases wrap : 2^64 ≤ va.toNat + len.toNat
  · exact .inr (ite_eq_left wrap)
  rw [ite_eq_right wrap,Leaf.result_eq m wr i (Access.nonempty ne (Nat.lt_of_not_ge wrap))]
  split <;> simp

theorem Access.result_frame (f : Frame (SlotInit.pages i) m r) (wr : Bool) (va len : Addr) :
    Access.result r wr i va len = Access.result m wr i va len := by
  unfold Access.result
  by_cases ne : len = 0
  · rw [ite_eq_left ne,ite_eq_left ne]
  rw [ite_eq_right ne,ite_eq_right ne]
  by_cases wrap : 2^64 ≤ va.toNat + len.toNat
  · rw [ite_eq_left wrap,ite_eq_left wrap]
  have lt := Access.nonempty ne (Nat.lt_of_not_ge wrap)
  have same : Leaf.Allowed r wr i va (va+len) ↔ Leaf.Allowed m wr i va (va+len) :=
    ⟨fun a => a.frame lt (fun p h => (f p h).symm),fun a => a.frame lt f⟩
  rw [ite_eq_right wrap,ite_eq_right wrap,Leaf.result_eq r wr i lt,Leaf.result_eq m wr i lt]
  by_cases ok : Leaf.Allowed m wr i va (va+len)
  · rw [ite_eq_left (same.mpr ok),ite_eq_left ok]
  · rw [ite_eq_right (mt same.mp ok),ite_eq_right ok]

namespace Bulk

structure Result (wr : Bool) (i : Fin 16) (va q len s ret : Addr) (x y : View) : Prop extends
    Post (dest wr i q len.toNat) s ret (Access.result x.ram wr i va len) x y where
  unchanged : len = 0 ∨ y.regs[0] ≠ 0 → Frame (fun a => ¬ scratch s a) x.ram y.ram
  bytes : y.regs[0] = 0 → Bytes wr x.ram y.ram i va q len.toNat
  keep : ∀ a, ¬ scratch s a → (peek x.ram a).isSome → (peek y.ram a).isSome

theorem Result.classify (h : Result wr i va q len s ret x y) :
    y.regs[0] = 0 ∨ y.regs[0] = Leaf.fault := by
  rw [h.result]; exact Access.result_cases _ _ _ _ _

theorem Result.backed (h : Result wr i va q len s ret x y)
    (stack : Space s) (present : UserRun.SlotBacked x.ram i) : UserRun.SlotBacked y.ram i := by
  intro a ha
  have := slot_high ha
  have := stack.low
  exact h.keep a (by unfold scratch Window; omega) (present a ha)

theorem Post.noCopy (h : Post (fun _ => False) s ret v x y)
    (eq : Access.result x.ram wr i va len = v) (stop : len = 0 ∨ v ≠ 0) :
    Result wr i va q len s ret x y := by
  have fr : Frame (fun a => ¬ scratch s a) x.ram y.ram := h.frame.mono fun _ ha => ⟨ha,id⟩
  refine ⟨⟨h.pc,h.sp,h.result.trans eq.symm,h.bx,h.bp,h.r12,h.r13,h.r14,h.r15,
    fr.mono fun _ a => a.1⟩,fun _ => fr,?_,?_⟩
  · intro zero l lt
    have empty := stop.resolve_right (fun nz => nz (h.result.symm.trans zero))
    simp [empty] at lt
  · intro a ha; rw [fr _ ha]; exact id

theorem Success.complete (h : Success wr i va q len s ret x y)
    (eq : Access.result x.ram wr i va len = 0) (ne : len ≠ 0) : Result wr i va q len s ret x y :=
  ⟨⟨h.pc,h.sp,h.result.trans eq.symm,h.bx,h.bp,h.r12,h.r13,h.r14,h.r15,h.frame⟩,
    fun bad => ((bad.resolve_left ne) h.result).elim,fun _ => h.bytes,h.keep⟩

theorem copy (m : Ram) (wr : Bool) (i : Fin 16) (va len : Addr) :
    ∃ n, ∀ {D J q s ret x}, Request m wr i va len s ret x →
      (len ≠ 0 → Access.result m wr i va len = 0 →
        Buffers HighCert.Writable D wr i (user (!wr) x) q len s x.ram) →
      (len ≠ 0 → Access.result m wr i va len = 0 →
        ∀ a v, journal wr x.ram i va q len.toNat a v → J a v) →
      HighCert.Track D J n x (Result wr i va q len s ret x) := by
  by_cases ne : len = 0
  · refine ⟨32,?_⟩
    intro D J q s ret x h _ _
    exact HighCert.Track.ofDirect ((empty ne h).weaken fun _ p =>
      p.noCopy (by rw [Access.result,ite_eq_left ne]) (.inl ne))
  by_cases good : Access.result m wr i va len = 0
  · obtain ⟨n,run⟩ := success ne good
    refine ⟨n,?_⟩
    intro D J q s ret x h b log
    have eq := (Access.result_frame h.frame wr va len).trans good
    exact (run h rfl (b ne good) (log ne good)).weaken fun _ p => p.complete eq ne
  obtain ⟨n,run⟩ := rejected good
  refine ⟨n,?_⟩
  intro D J q s ret x h _ _
  have eq := (Access.result_frame h.frame wr va len).trans
    ((Access.result_cases m wr i va len).resolve_left good)
  exact HighCert.Track.ofDirect ((run h).weaken fun _ p => p.noCopy eq (.inr (by decide)))

end Bulk

end Kernel.Proofs.Direct.UserCopy
