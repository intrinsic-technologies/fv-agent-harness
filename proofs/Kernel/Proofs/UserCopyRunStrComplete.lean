import Kernel.Proofs.UserCopyRunStrIteration

namespace Kernel.Proofs.Direct.UserCopy.Str
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {i : Fin 16} {s ret : Addr} {x y : View} {j : Nat}

theorem Empty.post (h : Empty s ret x y) (c : Caller i s ret x) (zero : x.regs[1] = 0) :
    Post i s ret x y := by
  have sub := c.toBounds.sub
  have start : Prefix i s x 0 y.ram := by
    refine ⟨Nat.zero_le _,h.frame.mono ?_,fun _ l => by omega⟩
    intro a ha
    have off := ha.1
    unfold scratch Window at off
    unfold Window
    omega
  refine ⟨h.pc,h.sp,h.regs 3 (by decide) (by decide),h.regs 5 (by decide) (by decide),
    h.regs 12 (by decide) (by decide),h.regs 13 (by decide) (by decide),
    h.regs 14 (by decide) (by decide),h.regs 15 (by decide) (by decide),
    start.fullFrame,start.keep c.toBounds,x.regs[1].toNat,?_,?_⟩
  · rw [zero]; exact start
  · rw [h.result]
    apply Outcome.full
    intro l hl
    simp [zero] at hl

theorem loop (c : Caller i s ret x) (fuel : Nat) (lt : j < x.regs[1].toNat)
    (bound : x.regs[1].toNat ≤ j+fuel) :
    ∃ n, ∀ {D J y}, Running i s ret x j y → HighCert.Track D J n y (Post i s ret x) := by
  induction fuel generalizing j with
  | zero => omega
  | succ fuel ih =>
    by_cases miss : pa i x j = 0
    · refine ⟨lookupCost i x j + (7+8),?_⟩
      intro D J y h
      exact HighCert.Track.ofDirect ((h.locate c).bind fun _ t => t.miss c lt miss)
    by_cases nul : byte i x j = 0
    · refine ⟨lookupCost i x j + ((9+8)+(2+8)),?_⟩
      intro D J y h
      refine (HighCert.Track.ofDirect (h.locate c)).bind ?_
      intro z t
      exact (t.copy c lt miss).bind fun _ w => HighCert.Track.ofDirect (w.nul c lt nul)
    by_cases last : j+1 = x.regs[1].toNat
    · refine ⟨lookupCost i x j + ((9+8)+(3+(2+8))),?_⟩
      intro D J y h
      refine (HighCert.Track.ofDirect (h.locate c)).bind ?_
      intro z t
      exact (t.copy c lt miss).bind fun _ w => HighCert.Track.ofDirect (w.full c nul last)
    have more : j+1 < x.regs[1].toNat := by omega
    obtain ⟨n,run⟩ := ih more (by omega)
    refine ⟨lookupCost i x j + ((9+8)+(3+n)),?_⟩
    intro D J y h
    refine (HighCert.Track.ofDirect (h.locate c)).bind ?_
    intro z t
    refine (t.copy c lt miss).bind ?_
    intro w a
    exact (HighCert.Track.ofDirect (a.more nul more)).bind fun _ next => run next

theorem copy_str_from_user (c : Caller i s ret x) :
    ∃ n, ∀ {D J}, HighCert.Track D J n x (Post i s ret x) := by
  by_cases empty : x.regs[1] = 0
  · refine ⟨20,?_⟩
    intro D J
    exact HighCert.Track.ofDirect ((zero c.pc c.sp c.area c.fetch c.target empty).weaken
      fun _ r => r.post c empty)
  have lt : 0 < x.regs[1].toNat := Nat.pos_of_ne_zero fun h =>
    empty (BitVec.eq_of_toNat_eq h)
  obtain ⟨n,run⟩ := loop c x.regs[1].toNat lt (by omega)
  refine ⟨(12+8)+n,?_⟩
  intro D J
  exact (HighCert.Track.ofDirect (c.enter empty)).bind fun _ h => run h

end Kernel.Proofs.Direct.UserCopy.Str
