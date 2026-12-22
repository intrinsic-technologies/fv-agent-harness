import Kernel.Proofs.PrepCopyMemory

namespace Kernel.Proofs.Direct.PrepCopy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def next (body stop : Addr) (n k : Nat) : Addr := if k = n then stop else body

structure Loop (x : View) (s dst d a : Addr) (n : Nat) (rev : Bool)
    (body stop : Addr) (k : Nat) (y : View) : Prop where
  pc : y.pc = next body stop n k
  ptr : y.regs[0] = dst
  idx : y.regs[1] = if n = 0 then x.regs[1] else bump (if rev then n-k else k)
  len : y.regs[2] = bump (if rev then n-k else n)
  sp : y.regs[4] = s
  regs : KeepsRegs [0,1,2,4,5,7] x.regs y.regs
  mem : Progress x.ram (memStore x.ram s x.regs[5]) y.ram d a n rev k

structure Post (s ret dst d a : Addr) (n : Nat) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+16
  ptr : y.regs[0] = dst
  regs : KeepsRegs [0,1,2,4,7] x.regs y.regs
  copied : Copied x.ram y.ram d a n
  frame : Frame (outside s d n) x.ram y.ram
  present : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome

variable {s ret dst d a body stop : Addr} {rev : Bool} {n k : Nat} {x y : View}

theorem forward_branch (body stop : Addr) (hi : k ≤ n) (hn : n < 2^64) :
    (if condHolds 5 (cmpSpec (bump n) (bump k)) then body else stop) =
    next body stop n k := by
  have eq : condHolds 5 (cmpSpec (bump n) (bump k)) =
      condHolds 5 (cmpSpec (bump k) (bump n)) := by rw [neq_branch,neq_branch,Bool.beq_comm]
  rw [eq]
  exact bump_branch _ hi hn _ _

theorem bump_ne (hn : n < 2^64) (ne : n ≠ 0) : bump n ≠ 0 := by
  intro eq
  have t := congrArg BitVec.toNat eq
  rw [bump,addr_nat hn] at t
  exact ne t

theorem readback {P} (stack : Inside P s 16)
    (separate : n ≠ 0 → Separate s 16 d n) (fetch : memLoad x.ram (s+8) 64 = ret)
    (l : Loop x s dst d a n rev body stop n y) :
    memLoad y.ram s 64 = x.regs[5] ∧ memLoad y.ram (s+8) 64 = ret := by
  have bound := stack.1
  have area : Inside (fun p => ¬ Window d.toNat n p) s 16 := by
    refine ⟨stack.1,stack.2.1,?_⟩
    intro p lo hi hp
    unfold Window at hp
    obtain ⟨_,_,disj⟩ := separate (by omega)
    omega
  have top : Inside (fun p => ¬ Window d.toNat n p) s 8 :=
    ⟨by omega,stack.2.1,fun p lo hi => area.2.2 p lo (by omega)⟩
  have tail : Inside (fun p => ¬ Window d.toNat n p) (s+8) 8 := area.sub 8 8 (by decide)
  constructor
  · rw [l.mem.frame.load top,word64_at]
  · rw [l.mem.frame.load tail,read_past _ _ _ _ _ ?_,fetch]
    unfold Separate
    rw [show (s+8).toNat = s.toNat + 8 from addr_sum _ 8 (by omega)]
    omega

theorem finish (l : Loop x s dst d a n rev body stop n y)
    (bound : s.toNat + 8 ≤ 2^64) (old : memLoad y.ram s 64 = x.regs[5]) :
    Post s ret dst d a n x ⟨ret,
      Vector.set (Vector.set (Vector.set y.regs 4 (y.regs[4]+8)) 5 (memLoad y.ram y.regs[4] 64)) 4
        (y.regs[4]+8+8),y.flags,y.ram⟩ := by
  refine ⟨rfl,?_,?_,?_,l.mem.finish,l.mem.outside_frame bound,l.mem.present⟩
  · simp [l.sp,BitVec.add_assoc]
  · simp [l.ptr]
  · intro j hj free
    simp at free
    obtain ⟨na,nc,nd,sp,di⟩ := free
    by_cases bp : j = 5
    · subst j
      simp [l.sp,old]
    · simp [Ne.symm sp,Ne.symm bp]
      exact l.regs j hj (by simp [na,nc,nd,sp,di,bp])

end Kernel.Proofs.Direct.PrepCopy
