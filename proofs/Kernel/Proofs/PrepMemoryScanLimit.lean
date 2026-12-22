import Kernel.Proofs.PrepMemoryScanNext

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan PrepMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {x y : View} {r : PhysRange} {i : Nat}

structure DescRegs (i : Nat) (r : PhysRange) (x : View) : Prop where
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  offset : x.regs[12] = bump (8*i)
  index : x.regs[15] = bump i
  lo : x.regs[3].setWidth 32 = spanLo r
  hi : x.regs[13].setWidth 32 = spanHi r

theorem DescRegs.keep (h : DescRegs i r x) (k : KeepsRegs [0,1,2,4,6,7,14] x.regs y.regs)
    (sp : y.regs[4] = 0x123fef0) : DescRegs i r y :=
  ⟨sp,(k 5 (by decide) (by decide)).trans h.bp,
    (k 12 (by decide) (by decide)).trans h.offset,(k 15 (by decide) (by decide)).trans h.index,
    (congrArg (BitVec.setWidth 32) (k 3 (by decide) (by decide))).trans h.lo,
    (congrArg (BitVec.setWidth 32) (k 13 (by decide) (by decide))).trans h.hi⟩

theorem key_limit (ip : x.pc = 0x20aa21) (g : DescRegs i r x)
    (hi : i < 4) :
    PrepCert.Cert w l 3 x (fun y =>
      y.pc = (if i = 2 then 0x20aa38 else 0x20aa2c) ∧ y.ram = x.ram ∧
      y.regs[0].setWidth 32 = 0x800000 ∧ DescRegs i r y) := by
  apply PrepCert.Cert.atPc ip
  prep_step ip20aa21
  prep_step ip20aa26 with [g.offset]
  prep_jcc ip20aa2a to 0x20aa38 else 0x20aa2c
  refine .done ⟨?_,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · change (if condHolds 4 (cmpSpec (bump (8*i)) (bump (8*2))) then
        (0x20aa38 : Addr) else 0x20aa2c) = _
    rw [offset_check hi 2 (by decide)]
    simp
  · simp
  · simpa using g.sp
  · simpa using g.bp
  · simpa using g.offset
  · simpa using g.index
  · simpa using g.lo
  · simpa using g.hi

theorem other_limit (ip : x.pc = 0x20aa2c) (g : DescRegs i r x)
    (ne : i ≠ 2) :
    PrepCert.Cert w l 2 x (fun y =>
      y.pc = 0x20aa38 ∧ y.ram = x.ram ∧
      y.regs[0].setWidth 32 = BitVec.ofNat 32 (limit i) ∧ DescRegs i r y) := by
  apply PrepCert.Cert.atPc ip
  prep_step ip20aa2c
  prep_jmp8 ip20aa31 to 0x20aa38
  refine .done ⟨rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [limit,ne]
  · simpa using g.sp
  · simpa using g.bp
  · simpa using g.offset
  · simpa using g.index
  · simpa using g.lo
  · simpa using g.hi

def limitCost (i : Nat) : Nat := 3 + if i = 2 then 0 else 2

theorem scan_limit (ip : x.pc = 0x20aa21) (regs : ScanRegs l i x)
    (fields : Endpoints r x) (hi : i < 4) :
    PrepCert.Cert w l (limitCost i) x (fun y =>
      y.pc = 0x20aa38 ∧ y.ram = x.ram ∧
      y.regs[0].setWidth 32 = BitVec.ofNat 32 (limit i) ∧ DescRegs i r y) := by
  have g : DescRegs i r x := ⟨regs.sp,regs.bp,regs.offset,regs.index,fields.lo,fields.hi⟩
  unfold limitCost
  refine (key_limit ip g hi).bind fun _ out => ?_
  obtain ⟨pc,ram,ax,next⟩ := out
  by_cases eq : i = 2
  · subst i
    exact .done ⟨pc,ram,ax,next⟩
  · rw [ite_eq_right eq] at pc ⊢
    exact (other_limit pc next eq).weaken fun _ done =>
      ⟨done.1,done.2.1.trans ram,done.2.2⟩

end Kernel.Proofs.Direct.PrepMemory
