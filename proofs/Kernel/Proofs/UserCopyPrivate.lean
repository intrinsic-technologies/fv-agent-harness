import Kernel.Proofs.HighCopyPrivate
import Kernel.Proofs.UserCopyRunSuccess

namespace Kernel.Proofs.Direct.UserCopy.Bulk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open HighCert (PTrack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem slot_private {i : Fin 16} {p : Addr} (ne : i ≠ 0)
    (h : (c6iMetalLayout.slotRange i).contains p) :
    ¬ Kernel.Spec.PageTable.privatePage.contains p := by
  intro hit
  have d := Kernel.Spec.PageTable.privatePage_layout.2.2.2 i ne
  unfold PhysRange.disjoint at d
  unfold PhysRange.contains at h hit
  omega

variable {m : Ram} {wr : Bool} {i : Fin 16} {va k q len s ret dst src p d a : Addr}
variable {j n : Nat} {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {x y z : View}

theorem Calling.invokePrivate (c : Calling wr s dst src len p x y)
    (h : Transfer D J wr s dst src len p d a x)
    (offA : C → ∀ k, k < count wr dst src len →
      ¬ Kernel.Spec.PageTable.privatePage.contains (a + bump k))
    (offD : C → ∀ k, k < count wr dst src len →
      ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k)) :
    PTrack C D J (HighCopy.cost (count wr dst src len)) y
      (HighCopy.Post (s-16) (memcpyRet wr) (outArg wr dst p) d a (count wr dst src len) y) := by
  obtain ⟨_,call⟩ := c.atCall
  refine HighCopy.memcpy_ptrack ⟨call.toArgs,?_,?_,?_,fun _ => h.out,fun _ => h.apart⟩
    h.source h.dest ?_ offA offD
  · exact fun _ => h.read.frame (c.frame.mono (separate_off h.spill))
  · exact fun _ => h.write.frame (c.frame.mono (separate_off h.out))
  · intro _
    have sp := h.spill
    unfold Separate at *
    omega
  · intro k hk b e
    apply h.log k hk b
    rw [← c.frame _ (separate_off h.spill _ (h.read.window k hk))]
    exact e

theorem cyclePrivate (h : Head m wr i s dst src len x) (ne : len ≠ 0)
    (pa : UserMap.translatePA m i (vaOf wr dst src) = p) (high : 2^32 ≤ p.toNat)
    (t : Transfer D J wr s dst src len p d a x)
    (offA : C → ∀ k, k < count wr dst src len →
      ¬ Kernel.Spec.PageTable.privatePage.contains (a + bump k))
    (offD : C → ∀ k, k < count wr dst src len →
      ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k)) :
    PTrack C D J (cycleCost m i (vaOf wr dst src) len) x (Step wr s dst src len d a x) := by
  unfold cycleCost
  refine (PTrack.ofDirect (prepare h ne pa high)).bind ?_
  intro y c
  refine (c.invokePrivate t offA offD).bind ?_
  intro z post
  obtain ⟨_,call⟩ := c.atCall
  have nz : p ≠ 0 := by intro eq; simp [eq] at high
  exact PTrack.ofDirect ((advance (call.resume post) nz).weaken fun _ r => c.step t post r)

theorem Progress.runPrivate (g : Progress wr i va k q len s ret x j y)
    (h : Request m wr i va len s ret x) (b : Buffers HighCert.Writable D wr i k q len s x.ram)
    (span : Span m wr i va len) (lt : j < len.toNat)
    (record : ∀ a v, journal wr x.ram i va q len.toNat a v → J a v)
    (slot : C → i ≠ 0)
    (offK : C → ∀ n, n < len.toNat → ¬ Kernel.Spec.PageTable.privatePage.contains (q + bump n)) :
    PTrack C D J (cycleCost m i (va+bump j) (len-bump j)) y
      (Progress wr i va k q len s ret x (j+amount va len j)) := by
  have c := span.piece lt b.tree h.frame
  have t := c.transfer b (g.buffers h.space b) h.space.low g.frame record
  have user : C → ∀ n, n < count wr (ptr wr va k j) (ptr wr k va j) (len-bump j) →
      ¬ Kernel.Spec.PageTable.privatePage.contains
        (UserMap.translatePA m i (va+bump j) + bump n) := by
    intro hc n hn
    rw [taken] at hn
    have size := c.size
    exact slot_private (slot hc) (Kernel.Spec.PageTable.userByteAddress_in_slot
      (HighCopy.chunk_byte c.access (by omega)))
  have kern : C → ∀ n, n < count wr (ptr wr va k j) (ptr wr k va j) (len-bump j) →
      ¬ Kernel.Spec.PageTable.privatePage.contains (q + bump j + bump n) := by
    intro hc n hn
    rw [taken] at hn
    have fit := c.fit
    rw [BitVec.add_assoc,bump_add]
    exact offK hc (j+n) (by omega)
  have offA : C → ∀ n, n < count wr (ptr wr va k j) (ptr wr k va j) (len-bump j) →
      ¬ Kernel.Spec.PageTable.privatePage.contains
        (vaOf wr (q+bump j) (UserMap.translatePA m i (va+bump j)) + bump n) := by
    intro hc n hn
    cases wr
    · exact user hc n hn
    · exact kern hc n hn
  have offD : C → ∀ n, n < count wr (ptr wr va k j) (ptr wr k va j) (len-bump j) →
      ¬ Kernel.Spec.PageTable.privatePage.contains
        (vaOf wr (UserMap.translatePA m i (va+bump j)) (q+bump j) + bump n) := by
    intro hc n hn
    cases wr
    · exact kern hc n hn
    · exact user hc n hn
  have run := cyclePrivate (g.head h b) (pending lt)
    (congrArg (UserMap.translatePA m i) (selected wr va k j)) c.high t offA offD
  rw [selected] at run
  exact run.weaken fun _ step => g.next h.space b span c step

theorem Progress.donePrivate (g : Progress wr i va k q len s ret x len.toNat y)
    (h : Request m wr i va len s ret x) (b : Buffers HighCert.Writable D wr i k q len s x.ram) :
    PTrack C D J (2+9) y (Success wr i va q len s ret x) := by
  have eq : len-bump len.toNat = 0 :=
    BitVec.eq_of_toNat_eq ((remaining (Nat.le_refl len.toNat)).trans (Nat.sub_self _))
  refine PTrack.ofDirect ((test g.pc g.toCursors).bind ?_)
  intro z t
  refine (finish h.toCaller (t.pc.trans (ite_eq_left eq)) t.sp t.bp
    (v := 0) (by rw [t.mem,g.code]) (by rw [t.mem]; exact g.words)).weaken ?_
  intro w r
  refine ⟨r.post (by rw [t.mem]; exact g.frame),?_,?_,?_⟩
  all_goals rw [r.mem,t.mem]
  · exact g.bytes
  · exact (g.buffers h.space b).backed
  · exact g.keep

theorem loopPrivate (span : Span m wr i va len) (fuel : Nat) (le : j ≤ len.toNat)
    (bound : len.toNat ≤ j+fuel) :
    ∃ n, ∀ {C D J k q s ret x y}, Request m wr i va len s ret x →
      Buffers HighCert.Writable D wr i k q len s x.ram →
      (∀ a v, journal wr x.ram i va q len.toNat a v → J a v) →
      (C → i ≠ 0) →
      (C → ∀ n, n < len.toNat → ¬ Kernel.Spec.PageTable.privatePage.contains (q + bump n)) →
      Progress wr i va k q len s ret x j y →
      PTrack C D J n y (Success wr i va q len s ret x) := by
  induction fuel generalizing j with
  | zero =>
    have eq : j = len.toNat := by omega
    subst j
    exact ⟨2+9,fun h b _ _ _ g => g.donePrivate h b⟩
  | succ fuel ih =>
    by_cases eq : j = len.toNat
    · subst j
      exact ⟨2+9,fun h b _ _ _ g => g.donePrivate h b⟩
    have lt : j < len.toNat := by omega
    obtain ⟨pos,fit⟩ := amount_fit va lt
    obtain ⟨n,tail⟩ := ih fit (by omega)
    refine ⟨cycleCost m i (va+bump j) (len-bump j) + n,?_⟩
    intro C D J k q s ret x y h b record slot offK g
    exact (g.runPrivate h b span lt record slot offK).bind fun _ next =>
      tail h b record slot offK next

theorem successPrivate (ne : len ≠ 0) (good : Access.result m wr i va len = 0) :
    ∃ n, ∀ {C D J k q s ret x}, Request m wr i va len s ret x → user (!wr) x = k →
      Buffers HighCert.Writable D wr i k q len s x.ram →
      (∀ a v, journal wr x.ram i va q len.toNat a v → J a v) →
      (C → i ≠ 0) →
      (C → ∀ n, n < len.toNat → ¬ Kernel.Spec.PageTable.privatePage.contains (q + bump n)) →
      PTrack C D J n x (Success wr i va q len s ret x) := by
  obtain ⟨fit,allowed,n,pre⟩ := accepted ne good
  have span : Span m wr i va len := ⟨fit,allowed⟩
  obtain ⟨t,run⟩ := loopPrivate span len.toNat (Nat.zero_le _) (by omega)
  refine ⟨n+t,?_⟩
  intro C D J k q s ret x h arg b record slot offK
  refine (PTrack.ofDirect (pre h)).bind ?_
  intro y ready
  exact run h b record slot offK (Progress.first ready h.start arg h.size)

end Kernel.Proofs.Direct.UserCopy.Bulk
