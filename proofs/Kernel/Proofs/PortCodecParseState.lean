import Kernel.Proofs.PrepParamsLengthState
import Kernel.Proofs.PrepParamsByteLift

namespace Kernel.Proofs.Direct.PrepParams
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Elf Kernel.Spec.Platform Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure HexInput (e : PlatformEnv) (a : Addr) (x : View) : Prop where
  pc : x.pc = 0x20b010
  bank : Bank x.ram
  seed : e.bootSeed.size = 32
  digits : Bytes x.ram a (e.bootSeed.data.toList.flatMap pair)
  src : x.regs[14] = a
  dst : x.regs[3] = 0x123fef8
  idx : x.regs[0] = 0

structure HexPost (e : PlatformEnv) (x y : View) : Prop where
  pc : y.pc = 0x20b0a2
  keep : KeepsRegs [0,1,2,6,7,8,9,10,14] x.regs y.regs
  writes : Writes 0x123fec0 x.ram y.ram
  seed : Direct.Bytes y.ram 0x123fef8 32 (baByte e.bootSeed)

namespace HexLoop

structure Cursor (e : PlatformEnv) (a : Addr) (x : View) (i : Nat) (y : View) : Prop where
  src : y.regs[14] = a + bump (2*i)
  dst : y.regs[3] = 0x123fef8
  idx : y.regs[0] = bump i
  keep : KeepsRegs [0,1,2,6,7,8,9,10,14] x.regs y.regs
  writes : Writes 0x123fec0 x.ram y.ram
  seed : Direct.Bytes y.ram 0x123fef8 i (baByte e.bootSeed)

structure Preserved (y z : View) : Prop where
  ram : z.ram = y.ram
  keep : KeepsRegs [2,6,7,8,9,10] y.regs z.regs

variable {e : PlatformEnv} {a : Addr} {x y z t : View} {i : Nat}
variable {w : InitialWorld} {l : Loader}

theorem Preserved.trans (h : Preserved y z) (k : Preserved z t) : Preserved y t :=
  ⟨k.ram.trans h.ram,h.keep.trans k.keep⟩

theorem Cursor.start (h : HexInput e a x) : Cursor e a x 0 x :=
  ⟨by simp [h.src,bump],h.dst,h.idx,.refl _ _,.refl _ _,fun _ hi => by omega⟩

theorem Cursor.preserve (s : Cursor e a x i y) (h : Preserved y z) : Cursor e a x i z := by
  refine ⟨(h.keep 14 (by decide) (by decide)).trans s.src,
    (h.keep 3 (by decide) (by decide)).trans s.dst,
    (h.keep 0 (by decide) (by decide)).trans s.idx,
    s.keep.trans (h.keep.mono ?_),h.ram.symm ▸ s.writes,h.ram.symm ▸ s.seed⟩
  intro j hj
  simp at hj ⊢
  omega

theorem Cursor.digits (s : Cursor e a x i y) (h : HexInput e a x) (hi : i < 32) :
    Bytes y.ram y.regs[14] (pair (baByte e.bootSeed i)) := by
  rw [s.src]
  exact seed_pair ((s.writes.mono (by decide)).bytes h.digits) (by rw [h.seed]; exact hi)

theorem Cursor.guard (s : Cursor e a x i y) (h : HexInput e a x) (hi : i < 32)
    (v : BitVec 8) :
    PrepCert.Store y.ram (0x123fef8#64 + bump i) 1 ∧
    PrepCert.Permit w l (.store (0x123fef8#64 + bump i) v) := by
  have eq : (0x123fef8#64 + bump i).toNat = 0x123fef8 + i :=
    addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)
  have inside : Inside (Window 0x123fef8 32) (0x123fef8#64 + bump i) 1 :=
    ⟨by omega,by omega,fun p lo up => by unfold Window; omega⟩
  refine ⟨⟨⟨inside.1,⟨by omega,.inr inside.2.1⟩,?_,inside.apart ?_⟩,inside.apart ?_⟩,?_⟩
  · intro j hj
    have range := inside.byte j hj
    unfold Window at range
    apply s.writes.backed h.bank
    change 0x100000 ≤ _ ∧ _ < 0x40000000
    omega
  · intro p hs hp
    unfold Window at hp
    unfold PrepCert.Scratch at hs
    omega
  · intro p hs hp
    unfold Window at hp
    unfold PrepCert.Protected imm inText inRO BootPT.used at hs
    omega
  · intro p lo up
    exact .inl (.inr (.inl ⟨Nat.le_trans (by decide : _ ≤ 0x123fef8) (by omega),
      Nat.lt_of_lt_of_le (by omega : _ < 0x123ff18) (by decide)⟩))

theorem Cursor.next (s : Cursor e a x i y) (hi : i < 32)
    (decoded : y.regs[2].setWidth 8 = (baByte e.bootSeed i).toBitVec)
    (cl flags pc : Addr) :
    Cursor e a x (i+1) ⟨pc,
      ((((Vector.set y.regs 2 (bump i + 1)).set 1 cl).set 14 (y.regs[14]+2)).set 0 (bump i+1)),
      flags,memStore y.ram (0x123fef8#64 + bump i) (y.regs[2].setWidth 8)⟩ := by
  refine ⟨?_,?_,?_,?_,s.writes.trans (Writes.seed _ _ _ hi),seed_store hi s.seed decoded⟩
  · simp (disch := decide) only [Vector.getElem_set_self,Vector.getElem_set_ne,s.src]
    rw [BitVec.add_assoc,show bump (2*i) + 2 = bump (2*(i+1)) by
      rw [Nat.mul_add,Nat.mul_one]; exact bump_add _ _]
  · simp [s.dst]
  · simp [bump_next]
  · intro j hj keep
    have sub := s.keep j hj keep
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep
    simp (disch := omega) only [Vector.getElem_set_ne]
    exact sub

end HexLoop
end Kernel.Proofs.Direct.PrepParams
