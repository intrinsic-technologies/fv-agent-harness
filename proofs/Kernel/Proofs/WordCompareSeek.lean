import Kernel.Proofs.WordCompareScan

namespace Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

structure Layout where
  start : Addr
  hit : Addr
  inc : Addr
  full : Addr
  arg : Fin 32
  idx : Fin 32
  distinct : idx.val ≠ arg.val

def first : Layout := ⟨0x202d20,0x202d3c,0x202d2c,0x202d35,14,0,by decide⟩
def second : Layout := ⟨0x202d60,0x202d76,0x202d6c,0x202d74,14,1,by decide⟩
def dup : Layout := ⟨0x202f30,0x202f65,0x202f3b,0x202f43,7,1,by decide⟩

def Layout.pc (s : Layout) (i : Nat) := if i = 32 then s.full else s.start

def work (m : Ram) (p : Fin 16) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if memLoad m (cell p i) 16 = 0 then 2 else 5 + work m p (i+1) k

def Probe (s : Layout) : Prop :=
  ∀ {x : View} {p : Fin 16} {i : Nat}, i < 32 → x.pc = s.start →
    x.regs[s.arg.val] = procAddr p → x.regs[s.idx.val] = bump i →
    Cert 2 x (fun y => y.pc = (if memLoad x.ram (cell p i) 16 = 0 then s.hit else s.inc) ∧
      y.regs = x.regs ∧ y.ram = x.ram)

def Next (s : Layout) : Prop :=
  ∀ {x : View} {i : Nat}, i < 32 → x.pc = s.inc → x.regs[s.idx.val] = bump i →
    Cert 3 x (fun y => y.pc = s.pc (i+1) ∧
      y.regs = Vector.set x.regs s.idx.val (bump (i+1)) ∧ y.ram = x.ram)

structure Exit (s : Layout) (x : View) (val : Addr) (y : View) : Prop where
  path : (y.pc = s.full ∧ val = -24) ∨
    (y.pc = s.hit ∧ y.regs[s.idx.val] = val ∧ val ≠ -24)
  regs : KeepsRegs [s.idx.val] x.regs y.regs
  ram : y.ram = x.ram

variable {x : View} {p : Fin 16} {i : Nat}

theorem inTable (p : Fin 16) (hi : i < 32) : Inside Inputs (cell p i) 2 := by
  have bound := cell_nat p hi
  exact ⟨by omega,by omega,fun _ _ _ => .inl (.inl ⟨by omega,by omega⟩)⟩

theorem notFull (hi : i < 32) : bump i ≠ -24 := by
  intro e
  have t := congrArg BitVec.toNat e
  rw [bump,addr_nat (by omega)] at t
  change i = 18446744073709551592 at t
  omega

theorem seek (s : Layout) (probe : Probe s) (next : Next s)
    (k : Nat) (count : i+k = 32) (ip : x.pc = s.pc i)
    (arg : x.regs[s.arg.val] = procAddr p) (idx : x.regs[s.idx.val] = bump i) :
    Cert (work x.ram p i k) x (Exit s x (firstFree x.ram (procAddr p) i k)) := by
  induction k generalizing i x with
  | zero =>
    have last : i = 32 := count
    exact .done ⟨.inl ⟨ip.trans (ite_eq_left last),rfl⟩,.refl _ _,rfl⟩
  | succ k ih =>
    have hi : i < 32 := by omega
    have test := probe hi (ip.trans (ite_eq_right (Nat.ne_of_lt hi))) arg idx
    rw [work,firstFree]
    change Cert (if memLoad x.ram (cell p i) 16 = 0 then 2 else 5 + work x.ram p (i+1) k)
      x (Exit s x (if memLoad x.ram (cell p i) 16 = 0 then bump i else
        firstFree x.ram (procAddr p) (i+1) k))
    by_cases hit : memLoad x.ram (cell p i) 16 = 0
    · rw [ite_eq_left hit,ite_eq_left hit]
      refine test.weaken ?_
      rintro y ⟨yp,yr,ym⟩
      rw [ite_eq_left hit] at yp
      exact ⟨.inr ⟨yp,by rw [yr,idx],notFull hi⟩,by rw [yr]; exact .refl _ _,ym⟩
    · rw [ite_eq_right hit,ite_eq_right hit]
      refine (test.bind (m := 3) (R := fun z => z.pc = s.pc (i+1) ∧
        z.regs = Vector.set x.regs s.idx.val (bump (i+1)) ∧ z.ram = x.ram) ?_).bind ?_
      · rintro y ⟨yp,yr,ym⟩
        rw [ite_eq_right hit] at yp
        simpa only [yr,ym] using next hi yp (by rw [yr,idx])
      · rintro z ⟨zp,zr,zm⟩
        have step := ih (x := z) (i := i+1) (by omega) zp
          (by simp [zr,s.distinct,arg]) (by simp [zr])
        rw [zm] at step
        refine step.weaken ?_
        intro u h
        refine ⟨h.path,?_,h.ram.trans zm⟩
        intro j hj free
        have ne : s.idx.val ≠ j := fun e => free (by simp [e])
        simpa [zr,ne] using h.regs j hj free

theorem back32 (hi : i < 32) (start full : Addr) (f : Addr) :
    (if condHolds 5 (StatusFlags.ofRFLAGS
      ((cmpSpec ((bump (i+1)).setWidth 32) 32).store f)) then start else full) =
      (if i+1 = 32 then full else start) := by
  have eq : (bump (i+1)).setWidth 32 = 32 ↔ i+1 = 32 := by
    constructor
    · intro h
      have t := congrArg BitVec.toNat h
      rw [BitVec.toNat_setWidth,bump,addr_nat (by omega),Nat.mod_eq_of_lt (by omega)] at t
      exact t
    · intro h
      rw [h]; rfl
  simp only [StatusFlags.ofRFLAGS_store,neq_branch]
  by_cases last : i+1 = 32
  · rw [eq.mpr last,ite_eq_left last]; rfl
  · rw [beq_eq_false_iff_ne.mpr (mt eq.mp last),ite_eq_right last]; rfl

theorem back64 (hi : i < 32) (start full : Addr) (f : Addr) :
    (if condHolds 5 (StatusFlags.ofRFLAGS
      ((cmpSpec (bump (i+1)) 32).store f)) then start else full) =
      (if i+1 = 32 then full else start) := by
  have eq : bump (i+1) = 32 ↔ i+1 = 32 := by
    constructor
    · intro h
      have t := congrArg BitVec.toNat h
      rw [bump,addr_nat (by omega)] at t
      exact t
    · intro h
      rw [h]; rfl
  simp only [StatusFlags.ofRFLAGS_store,neq_branch]
  by_cases last : i+1 = 32
  · rw [eq.mpr last,ite_eq_left last]; rfl
  · rw [beq_eq_false_iff_ne.mpr (mt eq.mp last),ite_eq_right last]; rfl

end Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline
