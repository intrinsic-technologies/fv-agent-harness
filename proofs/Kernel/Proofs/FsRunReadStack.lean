import Kernel.Proofs.FsRunReadSites
import Kernel.Proofs.FsRunIsolation

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def saved (s : Addr) (x : View) : Ram :=
  let m := memStore x.ram (s+64) x.regs[5]
  let m := memStore m (s+56) x.regs[15]
  let m := memStore m (s+48) x.regs[14]
  let m := memStore m (s+40) x.regs[13]
  let m := memStore m (s+32) x.regs[12]
  let m := memStore m (s+24) x.regs[3]
  let m := memStore m (s+16) x.regs[0]
  memStore m (s+16) x.regs[2]

structure Stack (s : Addr) : Prop where
  lo : 0x1220000 ≤ s.toNat
  hi : s.toNat+80 ≤ 0x1240000

structure Words (x : View) (s ret : Addr) (m : Ram) : Prop where
  dst : memLoad m (s+16) 64 = x.regs[2]
  bx : memLoad m (s+24) 64 = x.regs[3]
  r12 : memLoad m (s+32) 64 = x.regs[12]
  r13 : memLoad m (s+40) 64 = x.regs[13]
  r14 : memLoad m (s+48) 64 = x.regs[14]
  r15 : memLoad m (s+56) 64 = x.regs[15]
  bp : memLoad m (s+64) 64 = x.regs[5]
  target : memLoad m (s+72) 64 = ret

structure Pushed (x : View) (s : Addr) (y : View) : Prop where
  pc : y.pc = 0x203392
  sp : y.regs[4] = s+16
  bp : y.regs[5] = s+64
  rest : KeepsRegs [4,5] x.regs y.regs
  ram : y.ram = saved s x

variable {x y : View} {s ret : Addr} {m r : Ram}

theorem Stack.area (h : Stack s) : Inside Workspace s 80 := by
  obtain ⟨lo,hi⟩ := h
  exact ⟨by omega,by omega,fun _ l u => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Stack.words (h : Stack s) (target : memLoad x.ram (s+72) 64 = ret) :
    Words x s ret (saved s x) := by
  have bound := h.hi
  constructor <;> unfold saved
  all_goals
    simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only
      [word64_at,read_past,target]

theorem saved_frame (x : View) (h : Stack s) :
    Frame (fun a => ¬ Window (s.toNat+16) 56 a) x.ram (saved s x) := by
  have bound := h.hi
  unfold saved
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => simp [BitVec.toNat_add]; omega
       case refine_3 => simp [Window,BitVec.toNat_add]; intros; omega)

theorem Words.frame (w : Words x s ret m) (st : Stack s)
    (f : Frame (Window (s.toNat+16) 64) m r) : Words x s ret r := by
  have lo := st.lo
  have hi := st.hi
  have get (k : Nat) (l : 16 ≤ k) (u : k+8 ≤ 80) :
      memLoad r (s+bump k) 64 = memLoad m (s+bump k) 64 := by
    apply f.load
    exact Inside.plus (by omega) (by omega) fun _ _ _ => ⟨by omega,by omega⟩
  exact ⟨(get 16 (by decide) (by decide)).trans w.dst,(get 24 (by decide) (by decide)).trans w.bx,
    (get 32 (by decide) (by decide)).trans w.r12,(get 40 (by decide) (by decide)).trans w.r13,
    (get 48 (by decide) (by decide)).trans w.r14,(get 56 (by decide) (by decide)).trans w.r15,
    (get 64 (by decide) (by decide)).trans w.bp,(get 72 (by decide) (by decide)).trans w.target⟩

theorem push (pc : x.pc = 0x203380) (sp : x.regs[4] = s+72) (st : Stack s) :
    Cert 9 x (Pushed x s) := by
  apply Cert.atPc pc
  slot_step ip203380 with [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 64 8 (by decide)
  slot_step ip203381 with [BitVec.add_assoc]
  slot_step ip203384 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 56 8 (by decide)
  slot_step ip203386 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 48 8 (by decide)
  slot_step ip203388 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 40 8 (by decide)
  slot_step ip20338a with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 32 8 (by decide)
  slot_step ip20338c with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 24 8 (by decide)
  slot_step ip20338d with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 16 8 (by decide)
  slot_step ip20338e with [BitVec.add_assoc]
  · exact st.area.sub 16 8 (by decide)
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp
  · intro j hj free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
