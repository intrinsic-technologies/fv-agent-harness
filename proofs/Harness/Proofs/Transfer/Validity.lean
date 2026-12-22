import Harness.Proofs.Transfer.Compare
import Harness.Proofs.Transfer.Segment

set_option autoImplicit false
namespace JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {p : Pipe} {a v : Word} {b : Bytes}

def valid (v : Word) (b : Bytes) : Bool :=
  decide (0 < v.toInt ∧ v.toInt.toNat ≤ count b)

section
omit [Bindings] translation events [MemoryModel σ]

private theorem small_count (b : Bytes) :
    (BitVec.ofNat 64 (count b)).toInt = (count b : Int) := by
  have h : count b ≤ 4096 := Nat.min_le_right _ _
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega),ite_eq_left (by omega)]

private theorem comperr (v : Word) (b : Bytes) :
    ((if !decide (v.toInt ≤ (BitVec.ofNat 64 (count b)).toInt) then 1 else 0) |||
     (if decide (v.toInt ≤ 0) then 1 else 0) : BitVec 8) =
      if valid v b then 0 else 1 := by
  rw [small_count]
  unfold valid
  by_cases l : v.toInt ≤ 0
  · have le : v.toInt ≤ count b := by omega
    simp [l,le]
  · by_cases le : v.toInt ≤ count b
    · have ok : 0 < v.toInt ∧ v.toInt.toNat ≤ count b := by omega
      simp [l,le,ok]
    · simp [l,le]

private theorem lowByte {x : BitVec 8} {z : Word} {j : Reg}
    (e : gpr s j = mergeGPR 8 x z) : octet s j = x := by
  rw [octet,e,Refine.setWidth_mergeGPR _ _ (by decide) (by decide),BitVec.setWidth_eq]

end

theorem checkReturn (h : Here s 0x24) (ret : gpr s 0 = v)
    (size : gpr s 2 = BitVec.ofNat 64 (count b)) :
    ∃ t, Segment s t 5 0x32 [1,2] ∧ octet t 2 = (if valid v b then 0 else 1) ∧
      (status t).ZF = valid v b := by
  obtain ⟨u,eu,l⟩ := positiveTest h
  obtain ⟨x,ex⟩ := storeNonpositive eu.atNext
  obtain ⟨y,ey,g⟩ := limitTest ex.atNext
  obtain ⟨z,ez⟩ := storeExcess ey.atNext
  obtain ⟨t,et,zf⟩ := combine ez.atNext
  have cx := lowByte ex.val
  have dz := lowByte ez.val
  rw [l,ret] at cx
  rw [g,ex.keep 0 (by decide),eu.keep,ret,ex.keep 2 (by decide),eu.keep,size] at dz
  have cz : octet z 1 = octet x 1 :=
    congrArg (BitVec.setWidth 8) ((ez.keep 1 (by decide)).trans (ey.keep 1))
  have e := lowByte et.val
  rw [cz,cx,dz,comperr] at zf e
  refine ⟨t,((((eu.seg.append ex.seg).append ey.seg).append ez.seg).append et.seg).frame_as
    (by decide),e,?_⟩
  rw [zf]
  cases valid v b <;> rfl

end JobChannel.CoreTransfer
