import Kernel.Proofs.RngLoop

namespace Kernel.Proofs.Direct.Rng
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def OutsideStack (p : Addr) := ¬ Window 0x123ffd0 40 p

def OutsideState (p : Addr) := ¬ Window 0x629940 40 p

def Untouched (p : Addr) := OutsideStack p ∧ OutsideState p

def resetCounter (m : Ram) := memStore m 0x629960 0#64

variable {m m' : Ram} {rs : Regs} {seed : Seed} {x : View}

theorem stack_slot (m : Ram) (v : Addr) (a : Nat) (lo : 0x123ffd0 ≤ a)
    (hi : a ≤ 0x123fff0) : Frame OutsideStack m (memStore m (BitVec.ofNat 64 a) v) := by
  apply away (high := by omega)
  intro p hp
  unfold OutsideStack Window at *; omega

theorem stack_frame (m : Ram) (rs : Regs) : Frame OutsideStack m (stack m rs) :=
  (stack_slot m rs[5] 0x123fff0 (by decide) (by decide)).trans
  ((stack_slot _ rs[3] 0x123ffe8 (by decide) (by decide)).trans
  ((stack_slot _ rs[0] 0x123ffe0 (by decide) (by decide)).trans
  ((stack_slot _ 0x208013 0x123ffd8 (by decide) (by decide)).trans
   (stack_slot _ 0x123fff0 0x123ffd0 (by decide) (by decide)))))

theorem stack_seed (rs : Regs) (s : seeded seed m) : seeded seed (stack m rs) := by
  apply Bytes.frame s (stack_frame _ _) (by decide)
  intro p hp
  unfold OutsideStack Window at *; omega

theorem stack_dword (m : Ram) (rs : Regs) : dword (stack m rs) 7 = dword m 7 := by
  apply (stack_frame _ _).load
  change Inside OutsideStack 0x80101c 4
  refine ⟨by decide,by decide,?_⟩
  intro p hp hq
  change 0x80101c ≤ p.toNat at hp
  change p.toNat < 0x801020 at hq
  unfold OutsideStack Window; omega

theorem outside_ret (m : Ram) (v : Addr) :
    Frame (Window 0x123ffd8 8) m (memStore m 0x123ffd0 v) := by
  apply away m 0x123ffd0 v (by decide)
  intro p hp
  unfold Window at *; omega

theorem saved_ret (m : Ram) (rs : Regs) : memLoad (stack m rs) 0x123ffd8 64 = 0x208013 := by
  have rd := (outside_ret (caller m rs) 0x123fff0).load (a := 0x123ffd8) (n := 64)
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  exact rd.trans (word64_at _ _ _)

theorem saved_bp (m : Ram) (rs : Regs) : memLoad (stack m rs) 0x123ffd0 64 = 0x123fff0 :=
  word64_at _ _ _

theorem reset_frame (m : Ram) :
    Frame (fun p => ¬ Window 0x629960 8 p) m (resetCounter m) :=
  away m 0x629960 0#64 (by decide) (fun _ h d => d h)

theorem state_frame (h : Loop rs (stack m rs) seed 8 x) :
    Frame OutsideState (stack m rs) (resetCounter x.ram) := by
  refine (h.frame.mono ?_).trans ((reset_frame _).mono ?_)
  · intro p hp; unfold OutsideState Outside Window at *; omega
  · intro p hp; unfold OutsideState Window at *; omega

theorem saved_words (h : Loop rs (stack m rs) seed 8 x) :
    memLoad (resetCounter x.ram) 0x123ffd0 64 = 0x123fff0 ∧
    memLoad (resetCounter x.ram) 0x123ffd8 64 = 0x208013 := by
  have rd := state_frame h
  constructor
  · refine Eq.trans (rd.load ?_) (saved_bp _ _)
    refine ⟨by decide,by decide,fun p lo hi => ?_⟩
    change 0x123ffd0 ≤ p.toNat at lo
    unfold OutsideState Window; omega
  · refine Eq.trans (rd.load ?_) (saved_ret _ _)
    refine ⟨by decide,by decide,fun p lo hi => ?_⟩
    change 0x123ffd8 ≤ p.toNat at lo
    unfold OutsideState Window; omega

theorem output_bytes (h : Loop rs (stack m rs) seed 8 x) :
    Bytes (resetCounter x.ram) 0x629940 32 seed := by
  apply Bytes.frame h.data (reset_frame _) (by decide)
  intro p hp
  unfold Window at *; omega

end Kernel.Proofs.Direct.Rng
