import Harness.Proofs.Transfer.Loop
import Harness.Proofs.Transfer.Validity

set_option autoImplicit false
namespace JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable {p : Pipe} {a v : Word} {b : Bytes}

def delta (v : Word) (b : Bytes) := if valid v b then v.toInt.toNat else 0

section
omit [Bindings] translation events [MemoryModel σ]

theorem delta_bound (v : Word) (b : Bytes) : delta v b ≤ b.length := by
  unfold delta
  split
  · next h =>
    have ok := of_decide_eq_true h
    exact Nat.le_trans ok.2 (Nat.min_le_left _ _)
  · exact Nat.zero_le _

theorem delta_eq (v : Word) (b : Bytes) :
    (if valid v b then v else 0) = BitVec.ofNat 64 (delta v b) := by
  unfold delta
  split
  · next h =>
    have ok := (of_decide_eq_true h).1
    have pos : v.msb = false := by rw [BitVec.msb_eq_toInt]; simp; omega
    rw [BitVec.toNat_toInt_of_msb v pos,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rfl

end

private theorem chooseDelta (h : Here s 0x32) (ret : gpr s 0 = v)
    (zero : gpr s 10 = 0) (flag : (status s).ZF = valid v b) :
    ∃ t, Segment s t 4 0x42 [1,11] ∧ gpr t 11 = BitVec.ofNat 64 (delta v b) ∧
      dword t 1 = BitVec.ofNat 32 (delta v b) := by
  obtain ⟨u,eu,fu⟩ := copyCount h
  obtain ⟨x,ex,fx⟩ := checkedCount eu.atNext
  obtain ⟨y,ey,fy⟩ := resetDelta ex.atNext
  obtain ⟨t,et⟩ := checkedDelta ey.atNext
  have f := ((eu.seg.append ex.seg).append ey.seg).append et.seg
  have c : dword u 1 = v.setWidth 32 := by
    rw [dword,eu.val,low32,dword,ret]
  have z : dword u 10 = 0 := by rw [dword,eu.keep 10 (by decide),zero]; rfl
  have c0 : gpr y 0 = v := by
    rw [ey.keep 0 (by decide),ex.keep 0 (by decide),eu.keep 0 (by decide),ret]
  refine ⟨t,f.frame_as (by decide),?_,?_⟩
  · rw [et.val,cond,condHolds_4,fy,fx,fu,flag,c0,ey.val,delta_eq]
  · rw [dword,et.keep 1 (by decide),ey.keep 1 (by decide),ex.val,low32,cond,condHolds_5,
        fu,flag,z,c,← BitVec.setWidth_ofNat_of_le (show 32 ≤ 64 by decide),← delta_eq]
    cases valid v b <;> rfl

def bump (a : Word) (n : Nat) := a + BitVec.ofNat 64 n

theorem adjust (h : Here s 0x32) (r : Regs p s a b.length)
    (lt : b.length < 2^32) (ret : gpr s 0 = v) (flag : (status s).ZF = valid v b) :
    ∃ t, Segment s t 6 0x48 [1,6,8,11] ∧
      Regs p t (bump a (delta v b)) (b.drop (delta v b)).length := by
  obtain ⟨u,eu,d,c⟩ := chooseDelta h ret r.zero flag
  obtain ⟨w,ew⟩ := reduceCount eu.dest
  obtain ⟨t,et⟩ := advance ew.atNext
  have f : Segment s t 6 0x48 [1,6,8,11] :=
    ((eu.append ew.seg).append et.seg).frame_as (by decide)
  have le := delta_bound v b
  refine ⟨t,f,(f.frame 7 (by decide)).trans r.fd,?_,?_,
    (f.frame.dword 9 (by decide)).trans r.mode,(f.frame 10 (by decide)).trans r.zero⟩
  · rw [et.val,ew.keep 6 (by decide),eu.frame 6 (by decide),r.buf,
        ew.keep 11 (by decide),d]; rfl
  · rw [dword,et.keep 8 (by decide),ew.val,low32,eu.frame.dword 8 (by decide),r.left32,c,
        List.length_drop,BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) le]

end JobChannel.CoreTransfer
