import Kernel.Proofs.ColdGuardRngWriteSites
import Kernel.Proofs.ByteFrame

namespace Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Stack (s : Addr) : Prop where
  lo : 0x1220000 ≤ s.toNat
  hi : s.toNat + 144 ≤ 0x1240000

def saved (s : Addr) (x : View) : Ram :=
  let m := memStore x.ram (s+128) x.regs[5]
  let m := memStore m (s+120) x.regs[15]
  let m := memStore m (s+112) x.regs[14]
  let m := memStore m (s+104) x.regs[13]
  let m := memStore m (s+96) x.regs[12]
  let m := memStore m (s+88) x.regs[3]
  memStore m (s+32) x.regs[2]

structure Words (x : View) (s : Addr) (m : Ram) : Prop where
  bx : memLoad m (s+88) 64 = x.regs[3]
  r12 : memLoad m (s+96) 64 = x.regs[12]
  r13 : memLoad m (s+104) 64 = x.regs[13]
  r14 : memLoad m (s+112) 64 = x.regs[14]
  r15 : memLoad m (s+120) 64 = x.regs[15]
  bp : memLoad m (s+128) 64 = x.regs[5]
  target : memLoad m (s+136) 64 = 0x20283e

structure Pushed (x : View) (s : Addr) (y : View) : Prop where
  pc : y.pc = 0x203485
  sp : y.regs[4] = s+16
  bp : y.regs[5] = s+128
  rest : KeepsRegs [4,5] x.regs y.regs
  ram : y.ram = saved s x

variable {x y : View} {s : Addr} {m r : Ram}

theorem Stack.area (h : Stack s) : Inside Workspace s 144 := by
  obtain ⟨lo,hi⟩ := h
  exact ⟨by omega,by omega,fun _ l u => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Stack.inputs (h : Stack s) : Inside Inputs s 144 :=
  h.area.mono fun _ => Workspace.input

theorem Stack.words (h : Stack s) (target : memLoad x.ram (s+136) 64 = 0x20283e) :
    Words x s (saved s x) := by
  have bound := h.hi
  constructor <;> unfold saved
  all_goals
    simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only
      [word64_at,read_past,target]

theorem saved_buffer (x : View) (s : Addr) :
    memLoad (saved s x) (s+32) 64 = x.regs[2] := word64_at _ _ _

theorem saved_frame (x : View) (h : Stack s) :
    Frame (fun a => ¬ Window s.toNat 136 a) x.ram (saved s x) := by
  have bound := h.hi
  unfold saved
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => simp [BitVec.toNat_add]; omega
       case refine_3 => simp [Window,BitVec.toNat_add]; intros; omega)

theorem saved_keep (x : View) (s p : Addr) (h : (peek x.ram p).isSome) :
    (peek (saved s x) p).isSome := by
  unfold saved
  iterate 7 apply memStore_isSome
  exact h

theorem Words.frame (w : Words x s m) (st : Stack s)
    (fr : Frame (Window (s.toNat+88) 56) m r) : Words x s r := by
  have lo := st.lo
  have hi := st.hi
  have get (k : Nat) (l : 88 ≤ k) (u : k+8 ≤ 144) :
      memLoad r (s+bump k) 64 = memLoad m (s+bump k) 64 := by
    apply fr.load
    exact Inside.plus (by omega) (by omega) fun _ _ _ => ⟨by omega,by omega⟩
  exact ⟨(get 88 (by decide) (by decide)).trans w.bx,(get 96 (by decide) (by decide)).trans w.r12,
    (get 104 (by decide) (by decide)).trans w.r13,(get 112 (by decide) (by decide)).trans w.r14,
    (get 120 (by decide) (by decide)).trans w.r15,(get 128 (by decide) (by decide)).trans w.bp,
    (get 136 (by decide) (by decide)).trans w.target⟩

theorem push (pc : x.pc = 0x203470) (sp : x.regs[4] = s+136) (st : Stack s) :
    Cert 9 x (Pushed x s) := by
  apply Cert.atPc pc
  slot_step ip203470 with [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 128 8 (by decide)
  slot_step ip203471 with [BitVec.add_assoc]
  slot_step ip203474 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 120 8 (by decide)
  slot_step ip203476 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 112 8 (by decide)
  slot_step ip203478 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 104 8 (by decide)
  slot_step ip20347a with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 96 8 (by decide)
  slot_step ip20347c with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 88 8 (by decide)
  slot_step ip20347d with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  slot_step ip203481 with [BitVec.add_assoc]
  · exact st.area.sub 32 8 (by decide)
  refine .done ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp
  · intro j hj free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]

end Kernel.Proofs.Direct.SlotModel.ColdGuardWrite
