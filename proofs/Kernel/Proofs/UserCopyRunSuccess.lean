import Kernel.Proofs.UserCopyRunProgress

namespace Kernel.Proofs.Direct.UserCopy.Bulk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {m : Ram} {i : Fin 16} {wr : Bool} {va k q len s ret : Addr}
variable {j : Nat} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {x y : View}

theorem Request.space (h : Request m wr i va len s ret x) : Space s :=
  ⟨h.lo,h.hi,h.lower.1⟩

theorem Progress.head (g : Progress wr i va k q len s ret x j y)
    (h : Request m wr i va len s ret x) (b : Buffers HighCert.Writable D wr i k q len s x.ram) :
    Head m wr i s (ptr wr va k j) (ptr wr k va j) (len-bump j) y :=
  ⟨g.toCursors,g.pc,g.slot,⟨h.lo,by have := h.hi; omega,
    h.data.frame (g.frame.mono (h.space.layout b)),(g.buffers h.space b).tree⟩,
    h.hi,h.area,h.frame.trans (g.frame.mono (h.space.pages b))⟩

theorem Progress.run (g : Progress wr i va k q len s ret x j y)
    (h : Request m wr i va len s ret x) (b : Buffers HighCert.Writable D wr i k q len s x.ram)
    (span : Span m wr i va len) (lt : j < len.toNat)
    (record : ∀ a v, journal wr x.ram i va q len.toNat a v → J a v) :
    HighCert.Track D J (cycleCost m i (va+bump j) (len-bump j)) y
      (Progress wr i va k q len s ret x (j+amount va len j)) := by
  have c := span.piece lt b.tree h.frame
  have t := c.transfer b (g.buffers h.space b) h.space.low g.frame record
  have run := cycle (g.head h b) (pending lt)
    (congrArg (UserMap.translatePA m i) (selected wr va k j)) c.high t
  rw [selected] at run
  exact run.weaken fun _ step => g.next h.space b span c step

theorem Progress.done (g : Progress wr i va k q len s ret x len.toNat y)
    (h : Request m wr i va len s ret x) (b : Buffers HighCert.Writable D wr i k q len s x.ram) :
    HighCert.Track D J (2+9) y (Success wr i va q len s ret x) := by
  have eq : len-bump len.toNat = 0 :=
    BitVec.eq_of_toNat_eq ((remaining (Nat.le_refl len.toNat)).trans (Nat.sub_self _))
  refine HighCert.Track.ofDirect ((test g.pc g.toCursors).bind ?_)
  intro z t
  refine (finish h.toCaller (t.pc.trans (ite_eq_left eq)) t.sp t.bp
    (v := 0) (by rw [t.mem,g.code]) (by rw [t.mem]; exact g.words)).weaken ?_
  intro w r
  refine ⟨r.post (by rw [t.mem]; exact g.frame),?_,?_,?_⟩
  all_goals rw [r.mem,t.mem]
  · exact g.bytes
  · exact (g.buffers h.space b).backed
  · exact g.keep

theorem loop (span : Span m wr i va len) (fuel : Nat) (le : j ≤ len.toNat)
    (bound : len.toNat ≤ j+fuel) :
    ∃ n, ∀ {D J k q s ret x y}, Request m wr i va len s ret x →
      Buffers HighCert.Writable D wr i k q len s x.ram →
      (∀ a v, journal wr x.ram i va q len.toNat a v → J a v) →
      Progress wr i va k q len s ret x j y →
      HighCert.Track D J n y (Success wr i va q len s ret x) := by
  induction fuel generalizing j with
  | zero =>
    have eq : j = len.toNat := by omega
    subst j
    exact ⟨2+9,fun h b _ g => g.done h b⟩
  | succ fuel ih =>
    by_cases eq : j = len.toNat
    · subst j
      exact ⟨2+9,fun h b _ g => g.done h b⟩
    have lt : j < len.toNat := by omega
    obtain ⟨pos,fit⟩ := amount_fit va lt
    obtain ⟨n,tail⟩ := ih fit (by omega)
    refine ⟨cycleCost m i (va+bump j) (len-bump j) + n,?_⟩
    intro D J k q s ret x y h b record g
    exact (g.run h b span lt record).bind fun _ next => tail h b record next

theorem success (ne : len ≠ 0) (good : Access.result m wr i va len = 0) :
    ∃ n, ∀ {D J k q s ret x}, Request m wr i va len s ret x → user (!wr) x = k →
      Buffers HighCert.Writable D wr i k q len s x.ram →
      (∀ a v, journal wr x.ram i va q len.toNat a v → J a v) →
      HighCert.Track D J n x (Success wr i va q len s ret x) := by
  obtain ⟨fit,allowed,n,pre⟩ := accepted ne good
  have span : Span m wr i va len := ⟨fit,allowed⟩
  obtain ⟨t,run⟩ := loop span len.toNat (Nat.zero_le _) (by omega)
  refine ⟨n+t,?_⟩
  intro D J k q s ret x h arg b record
  refine (HighCert.Track.ofDirect (pre h)).bind ?_
  intro y ready
  exact run h b record (Progress.first ready h.start arg h.size)

end Kernel.Proofs.Direct.UserCopy.Bulk
