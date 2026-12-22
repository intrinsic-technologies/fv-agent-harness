import Kernel.Proofs.ProcRecoveryScanStart
import X86Proofs.Refine.Lemma.Store

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def outside (s p : Addr) := ¬ Window (s.toNat+16) 88 p
def saved (s p : Addr) := Window (s.toNat+32) 16 p ∨ Window (s.toNat+56) 24 p
def totals (s p : Addr) := Window (s.toNat+80) 20 p
def stable (s p : Addr) := outside s p ∨ saved s p ∨ totals s p

structure Fixed (s src entry : Addr) (n : BitVec 16) (m : Ram) : Prop where
  source : memLoad m (s+32) 64 = src
  count : memLoad m (s+40) 64 = n.setWidth 64
  len : memLoad m (s+56) 64 = n.setWidth 64
  neg : memLoad m (s+64) 64 = -n.setWidth 64
  point : memLoad m (s+72) 64 = entry

structure Acc where
  high : Addr
  found : Bool
  loads : Nat

def Acc.empty : Acc := ⟨0,false,0⟩
def flag (b : Bool) : Addr := if b then 1 else 0

structure Values (s : Addr) (a : Acc) (m : Ram) : Prop where
  high : memLoad m (s+80) 64 = a.high
  found : memLoad m (s+88) 64 = flag a.found
  loads : memLoad m (s+96) 32 = BitVec.ofNat 32 a.loads

variable {s src entry : Addr} {n : BitVec 16} {m t : Ram} {a : Acc}

theorem dword_at (m : Ram) (p : Addr) (v : BitVec 32) :
    memLoad (memStore m p v) p 32 = v :=
  read_back m p v rfl (by decide)

theorem Values.low (v : Values s a m) :
    memLoad m (s+88) 32 = (flag a.found).setWidth 32 := by
  have h := extractLsb'_memLoad m (s+88) (n := 64) 0 32 (by decide) (by decide) (by decide)
  rw [show s+88 + BitVec.ofNat 64 (0/8) = s+88 from BitVec.add_zero _,v.found] at h
  rw [← h]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth,BitVec.extractLsb'_toNat]

theorem start_fixed (stack : Inside Workspace s 160) :
    Fixed s src entry n (startMem s src entry n m) := by
  have bound := stack.1
  constructor <;> unfold startMem first
  all_goals
    simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only
      [word64_at,read_past]

theorem start_values (stack : Inside Workspace s 160) :
    Values s Acc.empty (startMem s src entry n m) := by
  have bound := stack.1
  constructor <;> unfold startMem first
  all_goals
    simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only
      [word64_at,dword_at,read_past] <;> rfl

theorem start_frame (stack : Inside Workspace s 160) :
    Frame (outside s) m (startMem s src entry n m) := by
  have bound := stack.1
  unfold startMem first
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => simp [BitVec.toNat_add]; omega
       case refine_3 => simp [outside,Window,BitVec.toNat_add]; intros; omega)

theorem Fixed.frame (h : Fixed s src entry n m) (stack : Inside Workspace s 160)
    (f : Frame (saved s) m t) : Fixed s src entry n t := by
  have lo := stack.2.1
  have hi := stack.1
  have get (k : Nat) (left : 32 ≤ k ∧ k+8 ≤ 48 ∨ 56 ≤ k ∧ k+8 ≤ 80) :
      memLoad t (s+bump k) 64 = memLoad m (s+bump k) 64 :=
    f.load (Inside.plus (a := s) (k := k) (by omega) lo fun _ l u => by unfold saved Window; omega)
  exact ⟨(get 32 (by decide)).trans h.source,(get 40 (by decide)).trans h.count,
    (get 56 (by decide)).trans h.len,(get 64 (by decide)).trans h.neg,
    (get 72 (by decide)).trans h.point⟩

theorem Values.frame (h : Values s a m) (stack : Inside Workspace s 160)
    (f : Frame (totals s) m t) : Values s a t := by
  have lo := stack.2.1
  have hi := stack.1
  have get (k : Nat) (l : Nat) (low : 80 ≤ k) (fit : k+l ≤ 100) :
      Inside (totals s) (s+bump k) l :=
    Inside.plus (a := s) (k := k) (by omega) lo fun _ x y => ⟨by omega,by omega⟩
  exact ⟨(f.load (n := 64) (get 80 8 (by decide) (by decide))).trans h.high,
    (f.load (n := 64) (get 88 8 (by decide) (by decide))).trans h.found,
    (f.load (n := 32) (get 96 4 (by decide) (by decide))).trans h.loads⟩

theorem scratch_frame (low : 0x123fe00 ≤ s.toNat) (f : Frame (outside s) m t) :
    Frame scratch m t := by
  refine f.mono ?_
  intro p q
  unfold scratch Window at q
  unfold outside Window
  omega

end Kernel.Proofs.Direct.ProcRecovery.Scan
