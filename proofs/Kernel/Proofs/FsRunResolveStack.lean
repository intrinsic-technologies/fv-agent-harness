import Kernel.Proofs.FsRunResolveSites

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Stack (s : Addr) : Prop where
  lo : 0x1220000 ≤ s.toNat
  hi : s.toNat + 192 ≤ 0x123fff8

def saved (s : Addr) (x : View) : Ram :=
  let m := memStore x.ram (s+176) x.regs[5]
  let m := memStore m (s+168) x.regs[15]
  let m := memStore m (s+160) x.regs[14]
  let m := memStore m (s+152) x.regs[13]
  let m := memStore m (s+144) x.regs[12]
  memStore m (s+136) x.regs[3]

structure Words (x : View) (s ret : Addr) (m : Ram) : Prop where
  bx : memLoad m (s+136) 64 = x.regs[3]
  r12 : memLoad m (s+144) 64 = x.regs[12]
  r13 : memLoad m (s+152) 64 = x.regs[13]
  r14 : memLoad m (s+160) 64 = x.regs[14]
  r15 : memLoad m (s+168) 64 = x.regs[15]
  bp : memLoad m (s+176) 64 = x.regs[5]
  target : memLoad m (s+184) 64 = ret

structure Pushed (x : View) (s : Addr) (y : View) : Prop where
  pc : y.pc = 0x203f21
  sp : y.regs[4] = s+80
  bp : y.regs[5] = s+176
  rest : KeepsRegs [4,5] x.regs y.regs
  ram : y.ram = saved s x

variable {x y : View} {s ret : Addr} {m n : Ram}

theorem Stack.area (st : Stack s) : Inside Workspace s 192 := by
  obtain ⟨lo,hi⟩ := st
  exact ⟨by omega,by omega,fun _ l u => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Stack.words (st : Stack s) (target : memLoad x.ram (s+184) 64 = ret) :
    Words x s ret (saved s x) := by
  have bound := st.hi
  constructor <;> unfold saved
  all_goals simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only
    [word64_at,read_past,target]

theorem Words.frame (h : Words x s ret m) (st : Stack s)
    (fr : Frame (Window (s.toNat+136) 56) m n) : Words x s ret n := by
  have lo := st.lo
  have hi := st.hi
  have get (k : Nat) (l : 136 ≤ k) (u : k+8 ≤ 192) :
      memLoad n (s+bump k) 64 = memLoad m (s+bump k) 64 := by
    apply fr.load
    exact Inside.plus (by omega) (by omega) fun _ _ _ => ⟨by omega,by omega⟩
  exact ⟨(get 136 (by decide) (by decide)).trans h.bx,(get 144 (by decide) (by decide)).trans h.r12,
    (get 152 (by decide) (by decide)).trans h.r13,(get 160 (by decide) (by decide)).trans h.r14,
    (get 168 (by decide) (by decide)).trans h.r15,(get 176 (by decide) (by decide)).trans h.bp,
    (get 184 (by decide) (by decide)).trans h.target⟩

theorem saved_frame (x : View) (st : Stack s) :
    Frame (fun a => ¬ Window (s.toNat+136) 48 a) x.ram (saved s x) := by
  have bound := st.hi
  unfold saved
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => simp [BitVec.toNat_add]; omega
       case refine_3 => simp [Window,BitVec.toNat_add]; intros; omega)

theorem push (pc : x.pc = 0x203f10) (sp : x.regs[4] = s+184) (st : Stack s) :
    Cert 8 x (Pushed x s) := by
  apply Cert.atPc pc
  slot_step ip203f10 with [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 176 8 (by decide)
  slot_step ip203f11 with [BitVec.add_assoc]
  slot_step ip203f14 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 168 8 (by decide)
  slot_step ip203f16 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 160 8 (by decide)
  slot_step ip203f18 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 152 8 (by decide)
  slot_step ip203f1a with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 144 8 (by decide)
  slot_step ip203f1c with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 136 8 (by decide)
  slot_step ip203f1d with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp
  · intro j hj free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
