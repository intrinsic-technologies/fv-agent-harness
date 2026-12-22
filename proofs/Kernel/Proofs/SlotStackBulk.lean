import Kernel.Proofs.SlotStackLoop
import Kernel.Proofs.SlotStackMemcpy
import Kernel.Proofs.SlotPrivateCopy

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

stack_read UserCopy.Bulk.advance
stack_read UserCopy.Bulk.finish

variable {m : Ram} {wr : Bool} {i : Fin 16} {va k q len s ret dst src p d a : Addr}
variable {j n : Nat} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {x y z : View}

theorem UserCopy.Bulk.Calling.invokeTame (c : SlotModel.UserCopy.Bulk.Calling wr s dst src len p x y)
    (h : SlotModel.UserCopy.Bulk.Transfer D J wr s dst src len p d a x)
    (offA : C → ∀ k, k < Direct.UserCopy.Bulk.count wr dst src len →
      ¬ Kernel.Spec.PageTable.privatePage.contains (a + bump k))
    (offD : C → ∀ k, k < Direct.UserCopy.Bulk.count wr dst src len →
      ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (away : ∀ k, k < Direct.UserCopy.Bulk.count wr dst src len → ¬ K (d + bump k))
    (kfree : ∀ p, K p → ¬ KStack p)
    (lo : 0x1220000 ≤ (s-16).toNat) (hi : (s-16).toNat + 16 ≤ 0x1240000) :
    HighCert.ATrackT C K D J (Direct.HighCopy.cost (Direct.UserCopy.Bulk.count wr dst src len)) y
      (Direct.HighCopy.Post (s-16) (Direct.UserCopy.Bulk.memcpyRet wr)
        (Direct.UserCopy.Bulk.outArg wr dst p) d a (Direct.UserCopy.Bulk.count wr dst src len) y) := by
  obtain ⟨_,call⟩ := c.atCall
  refine HighCopy.memcpy_tame ⟨call.toArgs,?_,?_,?_,fun _ => h.out,fun _ => h.apart⟩
    h.source h.dest ?_ offA offD away kfree lo hi
  · exact fun _ => h.read.frame (c.frame.mono (Direct.UserCopy.Bulk.separate_off h.spill))
  · exact fun _ => h.write.frame (c.frame.mono (Direct.UserCopy.Bulk.separate_off h.out))
  · intro _
    have sp := h.spill
    unfold Separate at *
    omega
  · intro k hk b e
    apply h.log k hk b
    rw [← c.frame _ (Direct.UserCopy.Bulk.separate_off h.spill _ (h.read.window k hk))]
    exact e

theorem UserCopy.Bulk.cycleTame (h : SlotModel.UserCopy.Bulk.Head m wr i s dst src len x)
    (ne : len ≠ 0) (pa : Direct.UserMap.translatePA m i (Direct.UserCopy.Bulk.vaOf wr dst src) = p)
    (high : 2^32 ≤ p.toNat) (t : SlotModel.UserCopy.Bulk.Transfer D J wr s dst src len p d a x)
    (offA : C → ∀ k, k < Direct.UserCopy.Bulk.count wr dst src len →
      ¬ Kernel.Spec.PageTable.privatePage.contains (a + bump k))
    (offD : C → ∀ k, k < Direct.UserCopy.Bulk.count wr dst src len →
      ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (away : ∀ k, k < Direct.UserCopy.Bulk.count wr dst src len → ¬ K (d + bump k))
    (kfree : ∀ p, K p → ¬ KStack p) :
    HighCert.ATrackT C K D J (Direct.UserCopy.Bulk.cycleCost m i (Direct.UserCopy.Bulk.vaOf wr dst src) len)
      x (Direct.UserCopy.Bulk.Step wr s dst src len d a x) := by
  have dlo := h.data.lo
  have dhi := h.data.hi
  have s16 : (s-16).toNat + 16 = s.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
    omega
  unfold Direct.UserCopy.Bulk.cycleCost
  refine (HighCert.ATrackT.ofStack (UserCopy.Bulk.prepare h ne pa high) kfree).bind ?_
  intro y c
  refine (UserCopy.Bulk.Calling.invokeTame c t offA offD away kfree (by omega) (by omega)).bind ?_
  intro z post
  obtain ⟨_,call⟩ := c.atCall
  have nz : p ≠ 0 := by intro eq; simp [eq] at high
  exact HighCert.ATrackT.ofStack
    ((UserCopy.Bulk.advance (call.resume post) nz).weaken fun _ r => c.step t post r) kfree

theorem UserCopy.Bulk.Progress.runTame
    (g : Direct.UserCopy.Bulk.Progress wr i va k q len s ret x j y)
    (h : SlotModel.UserCopy.Bulk.Request m wr i va len s ret x)
    (b : Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable D wr i k q len s x.ram)
    (span : Direct.UserCopy.Bulk.Span m wr i va len) (lt : j < len.toNat)
    (record : ∀ a v, Direct.UserCopy.Bulk.journal wr x.ram i va q len.toNat a v → J a v)
    (slot : C → i ≠ 0)
    (offK : C → ∀ n, n < len.toNat → ¬ Kernel.Spec.PageTable.privatePage.contains (q + bump n))
    (kfree : ∀ p, K p → ¬ KStack p) (klow : ∀ p, K p → p.toNat < 2^32)
    (keepK : ∀ n, n < len.toNat → ¬ K (q + bump n)) :
    HighCert.ATrackT C K D J
      (Direct.UserCopy.Bulk.cycleCost m i (va+bump j) (len-bump j)) y
      (Direct.UserCopy.Bulk.Progress wr i va k q len s ret x
        (j+Direct.UserCopy.Bulk.amount va len j)) := by
  have c := span.piece lt b.tree h.frame
  have t := SlotModel.UserCopy.Bulk.Piece.transfer c b (g.buffers h.space b) h.space.low g.frame
    record
  have userP : ∀ n, n < Direct.UserCopy.Bulk.count wr (Direct.UserCopy.Bulk.ptr wr va k j)
      (Direct.UserCopy.Bulk.ptr wr k va j) (len-bump j) →
      (c6iMetalLayout.slotRange i).contains (Direct.UserMap.translatePA m i (va+bump j) + bump n) := by
    intro n hn
    rw [Direct.UserCopy.Bulk.taken] at hn
    have size := c.size
    exact Kernel.Spec.PageTable.userByteAddress_in_slot (HighCopy.chunk_byte c.access (by omega))
  have user : C → ∀ n, n < Direct.UserCopy.Bulk.count wr (Direct.UserCopy.Bulk.ptr wr va k j)
      (Direct.UserCopy.Bulk.ptr wr k va j) (len-bump j) →
      ¬ Kernel.Spec.PageTable.privatePage.contains
        (Direct.UserMap.translatePA m i (va+bump j) + bump n) :=
    fun hc n hn => Direct.UserCopy.Bulk.slot_private (slot hc) (userP n hn)
  have kernAt : ∀ n, n < Direct.UserCopy.Bulk.count wr (Direct.UserCopy.Bulk.ptr wr va k j)
      (Direct.UserCopy.Bulk.ptr wr k va j) (len-bump j) → q + bump j + bump n = q + bump (j+n) ∧
      j + n < len.toNat := by
    intro n hn
    rw [Direct.UserCopy.Bulk.taken] at hn
    have fit := c.fit
    refine ⟨?_,by omega⟩
    rw [BitVec.add_assoc,bump_add]
  have kern : C → ∀ n, n < Direct.UserCopy.Bulk.count wr (Direct.UserCopy.Bulk.ptr wr va k j)
      (Direct.UserCopy.Bulk.ptr wr k va j) (len-bump j) →
      ¬ Kernel.Spec.PageTable.privatePage.contains (q + bump j + bump n) := by
    intro hc n hn
    obtain ⟨eq,lt'⟩ := kernAt n hn
    rw [eq]
    exact offK hc (j+n) lt'
  have offA : C → ∀ n, n < Direct.UserCopy.Bulk.count wr (Direct.UserCopy.Bulk.ptr wr va k j)
      (Direct.UserCopy.Bulk.ptr wr k va j) (len-bump j) →
      ¬ Kernel.Spec.PageTable.privatePage.contains
        (Direct.UserCopy.Bulk.vaOf wr (q+bump j) (Direct.UserMap.translatePA m i (va+bump j)) +
          bump n) := by
    intro hc n hn
    cases wr
    · exact user hc n hn
    · exact kern hc n hn
  have offD : C → ∀ n, n < Direct.UserCopy.Bulk.count wr (Direct.UserCopy.Bulk.ptr wr va k j)
      (Direct.UserCopy.Bulk.ptr wr k va j) (len-bump j) →
      ¬ Kernel.Spec.PageTable.privatePage.contains
        (Direct.UserCopy.Bulk.vaOf wr (Direct.UserMap.translatePA m i (va+bump j)) (q+bump j) +
          bump n) := by
    intro hc n hn
    cases wr
    · exact kern hc n hn
    · exact user hc n hn
  have away : ∀ n, n < Direct.UserCopy.Bulk.count wr (Direct.UserCopy.Bulk.ptr wr va k j)
      (Direct.UserCopy.Bulk.ptr wr k va j) (len-bump j) →
      ¬ K (Direct.UserCopy.Bulk.vaOf wr (Direct.UserMap.translatePA m i (va+bump j)) (q+bump j) +
        bump n) := by
    intro n hn hk
    cases wr
    · obtain ⟨eq,lt'⟩ := kernAt n hn
      change K (q + bump j + bump n) at hk
      rw [eq] at hk
      exact keepK (j+n) lt' hk
    · have up := Direct.UserCopy.Bulk.slot_high (userP n hn)
      have := klow _ hk
      change (Direct.UserMap.translatePA m i (va+bump j) + bump n).toNat < 2^32 at this
      omega
  have run := UserCopy.Bulk.cycleTame (SlotModel.UserCopy.Bulk.Progress.head g h b)
    (Direct.UserCopy.Bulk.pending lt)
    (congrArg (Direct.UserMap.translatePA m i) (Direct.UserCopy.Bulk.selected wr va k j)) c.high t
    offA offD away kfree
  rw [Direct.UserCopy.Bulk.selected] at run
  exact run.weaken fun _ step => g.next h.space b span c step

theorem UserCopy.Bulk.Progress.doneTame
    (g : Direct.UserCopy.Bulk.Progress wr i va k q len s ret x len.toNat y)
    (h : SlotModel.UserCopy.Bulk.Request m wr i va len s ret x)
    (b : Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable D wr i k q len s x.ram)
    (kfree : ∀ p, K p → ¬ KStack p) :
    HighCert.ATrackT C K D J (2+9) y (Direct.UserCopy.Bulk.Success wr i va q len s ret x) := by
  have eq : len-bump len.toNat = 0 :=
    BitVec.eq_of_toNat_eq ((Direct.UserCopy.Bulk.remaining (Nat.le_refl len.toNat)).trans
      (Nat.sub_self _))
  refine HighCert.ATrackT.ofStack ((UserCopy.Bulk.test g.pc g.toCursors).bind ?_) kfree
  intro z t
  refine (UserCopy.Bulk.finish h.toCaller (t.pc.trans (ite_eq_left eq)) t.sp t.bp
    (v := 0) (by rw [t.mem,g.code]) (by rw [t.mem]; exact g.words)).weaken ?_
  intro w r
  refine ⟨r.post (by rw [t.mem]; exact g.frame),?_,?_,?_⟩
  all_goals rw [r.mem,t.mem]
  · exact g.bytes
  · exact (g.buffers h.space b).backed
  · exact g.keep

theorem UserCopy.Bulk.loopTame (span : Direct.UserCopy.Bulk.Span m wr i va len) (fuel : Nat)
    (le : j ≤ len.toNat) (bound : len.toNat ≤ j+fuel) :
    ∃ n, ∀ {C K D J k q s ret x y}, SlotModel.UserCopy.Bulk.Request m wr i va len s ret x →
      Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable D wr i k q len s x.ram →
      (∀ a v, Direct.UserCopy.Bulk.journal wr x.ram i va q len.toNat a v → J a v) →
      (C → i ≠ 0) →
      (C → ∀ n, n < len.toNat → ¬ Kernel.Spec.PageTable.privatePage.contains (q + bump n)) →
      (∀ p, K p → ¬ KStack p) → (∀ p, K p → p.toNat < 2^32) →
      (∀ n, n < len.toNat → ¬ K (q + bump n)) →
      Direct.UserCopy.Bulk.Progress wr i va k q len s ret x j y →
      HighCert.ATrackT C K D J n y (Direct.UserCopy.Bulk.Success wr i va q len s ret x) := by
  induction fuel generalizing j with
  | zero =>
    have eq : j = len.toNat := by omega
    subst j
    exact ⟨2+9,fun h b _ _ _ kfree _ _ g => UserCopy.Bulk.Progress.doneTame g h b kfree⟩
  | succ fuel ih =>
    by_cases eq : j = len.toNat
    · subst j
      exact ⟨2+9,fun h b _ _ _ kfree _ _ g => UserCopy.Bulk.Progress.doneTame g h b kfree⟩
    have lt : j < len.toNat := by omega
    obtain ⟨pos,fit⟩ := Direct.UserCopy.Bulk.amount_fit va lt
    obtain ⟨n,tail⟩ := ih fit (by omega)
    refine ⟨Direct.UserCopy.Bulk.cycleCost m i (va+bump j) (len-bump j) + n,?_⟩
    intro C K D J k q s ret x y h b record slot offK kfree klow keepK g
    exact (UserCopy.Bulk.Progress.runTame g h b span lt record slot offK kfree klow keepK).bind
      fun _ next => tail h b record slot offK kfree klow keepK next

theorem UserCopy.Bulk.successTame (ne : len ≠ 0)
    (good : Direct.UserCopy.Access.result m wr i va len = 0) :
    ∃ n, ∀ {C K D J k q s ret x}, SlotModel.UserCopy.Bulk.Request m wr i va len s ret x →
      Direct.UserCopy.Bulk.user (!wr) x = k →
      Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable D wr i k q len s x.ram →
      (∀ a v, Direct.UserCopy.Bulk.journal wr x.ram i va q len.toNat a v → J a v) →
      (C → i ≠ 0) →
      (C → ∀ n, n < len.toNat → ¬ Kernel.Spec.PageTable.privatePage.contains (q + bump n)) →
      (∀ p, K p → ¬ KStack p) → (∀ p, K p → p.toNat < 2^32) →
      (∀ n, n < len.toNat → ¬ K (q + bump n)) →
      HighCert.ATrackT C K D J n x (Direct.UserCopy.Bulk.Success wr i va q len s ret x) := by
  obtain ⟨fit,allowed,n,pre⟩ := UserCopy.Bulk.accepted ne good
  have span : Direct.UserCopy.Bulk.Span m wr i va len := ⟨fit,allowed⟩
  obtain ⟨t,run⟩ := UserCopy.Bulk.loopTame span len.toNat (Nat.zero_le _) (by omega)
  refine ⟨n+t,?_⟩
  intro C K D J k q s ret x h arg b record slot offK kfree klow keepK
  refine (HighCert.ATrackT.ofStack (pre h) kfree).bind ?_
  intro y ready
  exact run h b record slot offK kfree klow keepK
    (Direct.UserCopy.Bulk.Progress.first ready h.start arg h.size)

end Kernel.Proofs.Direct.SlotModel.StackCopy
