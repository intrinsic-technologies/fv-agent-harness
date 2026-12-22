import Kernel.Proofs.UserImageRunFinish

namespace Kernel.Proofs.Direct.UserImage
open X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open HighCert (Track)
open UserRun (SlotBacked)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s d : Fin 16} {m : Ram} {i : Nat}

theorem scan_loop_stable (tree : UserState.Tree m s) (left : Nat) (count : i + left = hugePages s)
    (lo : hugePages d ≤ i)
    (earlier : ∀ j, hugePages d ≤ j → j < i → WordAt m (flat s 35 j) 0) :
    ∃ n, ∀ x y : View, Frame (SlotInit.pages s) m x.ram → Scan s x i y → Cert n y (Checked s d x) := by
  induction left generalizing i with
  | zero =>
    have eq : i = hugePages s := by omega
    subst i
    refine ⟨0,fun x y hx l => .done (l.finish ?_)⟩
    exact Fits.frame earlier hx
  | succ k ih =>
    have hi : i < hugePages s := by omega
    have pos := flat_inside s (.inr rfl) (Nat.lt_of_lt_of_le hi (hugePages_bound s))
    rcases large_leaf tree (Nat.lt_of_lt_of_le hi (hugePages_bound s)) with zero | ⟨_,set⟩
    · have done : ∀ j, hugePages d ≤ j → j < i+1 → WordAt m (flat s 35 j) 0 := by
        intro j hj bound
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ bound) with eq|lt
        · exact eq.symm ▸ zero
        · exact earlier j hj lt
      obtain ⟨n,hnext⟩ := ih (i := i+1) (by omega) (by omega) done
      refine ⟨5+n,fun x y hx l => ?_⟩
      exact (scan_zero l hi (zero.frame hx pos.byte)).bind fun z next => hnext x z hx next
    · exact ⟨2,fun x y hx l => scan_reject l lo hi (WordAt.frame set hx pos.byte)⟩

theorem preflight_stable (tree : UserState.Tree m s) (d : Fin 16) :
    ∃ n, ∀ x : View, Frame (SlotInit.pages s) m x.ram → x.pc = 0x20bbe4 → x.regs[1] = bump (hugePages d) →
      x.regs[6] = table s 35 → x.regs[14] = bump (hugePages s) → Cert n x (Checked s d x) := by
  by_cases lt : hugePages d < hugePages s
  · obtain ⟨n,run⟩ := scan_loop_stable (i := hugePages d) (d := d) tree (hugePages s - hugePages d)
      (by omega) (Nat.le_refl _) (fun _ lo hi => by omega)
    exact ⟨3+n,fun x hx pc idx ptr src => (scan_enter pc idx ptr src lt).bind fun y l =>
      run x y hx l⟩
  · exact ⟨2,fun _ _ pc idx _ src => scan_skip pc idx src (by omega)⟩

theorem scan_stable (tree : UserState.Tree m s) (d : Fin 16) :
    ∃ n, ∀ x : View, Frame (SlotInit.pages s) m x.ram → Entry s d x → Cert n x (Scanned s d x) := by
  obtain ⟨n,run⟩ := preflight_stable tree d
  refine ⟨33+n,fun x eq h => (enter h).bind ?_⟩
  rintro y ⟨pc,idx,t⟩
  have fy : Frame (SlotInit.pages s) m y.ram := by
    rw [t.mem]
    exact eq.trans (stored_pages x s)
  refine (run y fy pc idx t.ptr t.src).weaken fun z q => ?_
  have result := q.result
  rw [t.mem] at result
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,t.keep.trans (q.regs.mono ?_),q.mem.trans t.mem⟩,result⟩
  · exact (q.regs 0 (by decide) (by decide)).trans t.index
  · exact (q.regs 4 (by decide) (by decide)).trans t.sp
  · exact (q.regs 5 (by decide) (by decide)).trans t.bp
  · exact (q.regs 6 (by decide) (by decide)).trans t.ptr
  · exact (q.regs 7 (by decide) (by decide)).trans t.high
  · exact (q.regs 12 (by decide) (by decide)).trans t.root
  · exact (q.regs 14 (by decide) (by decide)).trans t.src
  · simp

theorem small_loop_stable (tree : UserState.Tree m s) (ne : s ≠ d)
    (left : Nat) (count : i+left = 16384) :
    ∃ n, ∀ x y : View, Frame (SlotInit.pages s) m x.ram → SlotBacked x.ram s → SmallLoop s d x i y →
      Track (fun _ => False) (journal d) n y (SmallLoop s d x 16384) := by
  induction left generalizing i with
  | zero =>
    have eq : i = 16384 := by omega
    subst i
    exact ⟨0,fun _ _ _ _ h => .done h⟩
  | succ k ih =>
    have hi : i < 16384 := by omega
    obtain ⟨n,next⟩ := ih (i := i+1) (by omega)
    have pos := flat_inside s (.inl rfl) hi
    rcases small_leaf tree hi with zero | word
    · exact ⟨8+n,fun x _ eq parent h =>
        (Track.ofDirect (h.hole ne hi (zero.frame eq pos.byte))).bind fun z => next x z eq parent⟩
    · exact ⟨2593+n,fun x _ eq parent h =>
        (h.mapped ne hi parent (WordAt.frame word eq pos.byte)).bind fun z => next x z eq parent⟩

theorem large_loop_stable (tree : UserState.Tree m s) (ne : s ≠ d)
    (fit : Fits m s d)
    (left : Nat) (count : i+left = 16384) :
    ∃ n, ∀ x y : View, Frame (SlotInit.pages s) m x.ram → SlotBacked x.ram s → LargeLoop s d x i y →
      Track (fun _ => False) (journal d) n y (LargeLoop s d x 16384) := by
  induction left generalizing i with
  | zero =>
    have eq : i = 16384 := by omega
    subst i
    exact ⟨0,fun _ _ _ _ q => .done q⟩
  | succ k ih =>
    have hi : i < 16384 := by omega
    obtain ⟨n,next⟩ := ih (i := i+1) (by omega)
    have pos := flat_inside s (.inr rfl) hi
    rcases large_leaf tree hi with zero | ⟨hs,word⟩
    · exact ⟨holeCost s i+n,fun x _ eq parent a =>
        (Track.ofDirect (a.hole ne hi (zero.frame eq pos.byte))).bind fun z => next x z eq parent⟩
    · have hd := fit.dest hs word
      exact ⟨presentCost+n,fun x _ eq parent a =>
        (a.mapped ne hs hd parent (WordAt.frame word eq pos.byte)).bind fun z => next x z eq parent⟩

end Kernel.Proofs.Direct.UserImage
