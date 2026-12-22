import Kernel.Proofs.UserImageRunScan
import Kernel.Proofs.FsRecoveryTest

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap FsRecovery.Form16
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

theorem ip20bbf0 : Site 0x20bbf0 (test8 [] (.sib 6 (some 1) 3 .none) 1) :=
  ⟨test8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    test8_local _ _ _, by decide +kernel, by intro s t; rfl⟩

variable {s d : Fin 16} {x y : View} {i : Nat} {m : Ram} {a v : Addr}

theorem low_byte (h : WordAt m a v) : memLoad m a 8 = v.extractLsb' 0 8 := by
  apply BusMemory.ValueAt.ram _ rfl
  intro j hj
  have eq : j = 0 := by omega
  subst j
  exact (h 0 (by decide)).trans (congrArg some (storedByte_extractLsb' v 0))

theorem present_test (af : Bool) (b : Addr) :
    condHolds 5#4 (testSpec af ((b ||| 0xe7#64).extractLsb' 0 8) 1#8) = true := by
  change (!(((b ||| 0xe7#64).extractLsb' 0 8 &&& 1#8) == 0#8)) = true
  bv_kernel

theorem scan_test (l : Scan s x i y) (hi : i < hugePages s) (word : WordAt x.ram (flat s 35 i) v)
    (pc : Addr) (branch : ∀ af,
      (if condHolds 5#4 (testSpec af (v.extractLsb' 0 8) 1#8) then 0x20bd81#64 else 0x20bbfa#64) = pc) :
    Cert 2 y (fun z => z.pc = pc ∧ z.regs = y.regs ∧ z.ram = y.ram) := by
  have ip : y.pc = 0x20bbf0 := l.pc.trans (by simp [scanPc,Nat.ne_of_lt hi])
  have cell := flat_valid s (.inr rfl) (Nat.lt_of_lt_of_le hi (hugePages_bound s))
  have safe : Inside Inputs (flat s 35 i) 1 :=
    ⟨by have := cell.1; omega,cell.2.1,fun p lo up => .inl (cell.2.2 p lo (by omega))⟩
  apply Cert.atPc ip
  reg_step ip20bbf0 with [test8,l.ptr,l.index,scaled]
  · exact safe
  image_scan_taken []
  apply Cert.done
  refine ⟨?_,rfl,rfl⟩
  have read : memLoad y.ram (table s 35 + BitVec.ofNat 64 (8*i)) 8 = v.extractLsb' 0 8 := by
    rw [l.mem]
    exact low_byte word
  rw [read]
  exact branch _

theorem scan_zero (l : Scan s x i y) (hi : i < hugePages s)
    (zero : WordAt x.ram (flat s 35 i) 0) : Cert 5 y (Scan s x (i+1)) :=
  (scan_test l hi zero 0x20bbfa (fun _ => rfl)).bind (m := 3) fun _ t =>
    l.tail hi t.1 t.2.1 t.2.2

theorem scan_reject (l : Scan s x i y) (lo : hugePages d ≤ i) (hi : i < hugePages s)
    (set : PresentLarge x.ram s i) : Cert 2 y (Checked s d x) := by
  refine (scan_test l hi set 0x20bd81 (fun af => ite_eq_left (present_test af _))).weaken ?_
  rintro z ⟨ip,regs,mem⟩
  exact ⟨by rw [regs]; exact l.regs,mem.trans l.mem,.inr ⟨ip,i,lo,hi,set⟩⟩

theorem scan_loop (tree : UserState.Tree m s) (left : Nat) (count : i + left = hugePages s)
    (lo : hugePages d ≤ i)
    (earlier : ∀ j, hugePages d ≤ j → j < i → WordAt m (flat s 35 j) 0) :
    ∃ n, ∀ x y : View, x.ram = m → Scan s x i y → Cert n y (Checked s d x) := by
  induction left generalizing i with
  | zero =>
    have eq : i = hugePages s := by omega
    subst i
    refine ⟨0,fun x y hx l => .done (l.finish ?_)⟩
    rw [hx]
    exact earlier
  | succ k ih =>
    have hi : i < hugePages s := by omega
    rcases large_leaf tree (Nat.lt_of_lt_of_le hi (hugePages_bound s)) with zero | ⟨_,set⟩
    · have done : ∀ j, hugePages d ≤ j → j < i+1 → WordAt m (flat s 35 j) 0 := by
        intro j hj bound
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ bound) with eq|lt
        · exact eq.symm ▸ zero
        · exact earlier j hj lt
      obtain ⟨n,hnext⟩ := ih (i := i+1) (by omega) (by omega) done
      refine ⟨5+n,fun x y hx l => ?_⟩
      exact (scan_zero l hi (hx.symm ▸ zero)).bind fun z next => hnext x z hx next
    · exact ⟨2,fun x y hx l => scan_reject l lo hi (hx.symm ▸ set)⟩

theorem preflight (tree : UserState.Tree m s) (d : Fin 16) :
    ∃ n, ∀ x : View, x.ram = m → x.pc = 0x20bbe4 → x.regs[1] = bump (hugePages d) →
      x.regs[6] = table s 35 → x.regs[14] = bump (hugePages s) → Cert n x (Checked s d x) := by
  by_cases lt : hugePages d < hugePages s
  · obtain ⟨n,run⟩ := scan_loop (i := hugePages d) (d := d) tree (hugePages s - hugePages d)
      (by omega) (Nat.le_refl _) (fun _ lo hi => by omega)
    exact ⟨3+n,fun x hx pc idx ptr src => (scan_enter pc idx ptr src lt).bind fun y l =>
      run x y hx l⟩
  · exact ⟨2,fun _ _ pc idx _ src => scan_skip pc idx src (by omega)⟩

end Kernel.Proofs.Direct.UserImage
