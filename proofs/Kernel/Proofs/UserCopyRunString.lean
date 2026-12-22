import Kernel.Proofs.UserCopyRunStack
import Kernel.Proofs.BranchNear

namespace Kernel.Proofs.Direct.UserCopy.Str
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

theorem ip205dbd : Site 0x205dbd (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip205dbe : Site 0x205dbe (Form.store64 0x48 6 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205dc2 : Site 0x205dc2 (Form.signed32 0x48 0xc0 0xffffffea) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205dc9 : Site 0x205dc9 (Form.test64 0x48 0xc9) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip205dcc : Site 0x205dcc (Form.jcc32 4 0x92) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip205e64 : Site 0x205e64 (Form.add8 0x48 0xc4 8) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.add8_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

def localFrame (s : Addr) (x : View) : Ram :=
  memStore (memStore (saved (s+8) x) s x.regs[0]) s x.regs[6]

structure Start (s : Addr) (x y : View) : Prop where
  pc : y.pc = if x.regs[1] = 0 then 0x205e64 else 0x205dd2
  sp : y.regs[4] = s
  bp : y.regs[5] = s+48
  result : y.regs[0] = 0xffffffffffffffea
  regs : KeepsRegs [0,4,5] x.regs y.regs
  mem : y.ram = localFrame s x

variable {s ret : Addr} {x y z : View}

theorem local_frame (stack : Inside Workspace s 64) (x : View) :
    Frame (fun p => ¬ Window s.toNat 8 p) (saved (s+8) x) (localFrame s x) := by
  have bound := stack.1
  unfold localFrame
  refine Frame.afterWrite _ _ _ ?_ (by omega) fun _ hp lo hi => hp ⟨lo, hi⟩
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega) fun _ hp lo hi => hp ⟨lo, hi⟩

theorem frame (stack : Inside Workspace s 64) (x : View) :
    Frame (fun p => ¬ Window s.toNat 56 p) x.ram (localFrame s x) := by
  have bound := stack.1
  have add : (s+8).toNat = s.toNat+8 := addr_sum _ 8 (by omega)
  refine ((saved_frame (stack.sub 8 56 (by decide)) x).mono ?_).trans
    ((local_frame stack x).mono ?_)
  · change ∀ p, ¬ Window s.toNat 56 p → ¬ Window (s+8).toNat 48 p
    rw [add]
    unfold Window
    intros
    omega
  · intro p hp
    unfold Window at *
    omega

theorem words (stack : Inside Workspace s 64) (fetch : memLoad x.ram (s+56) 64 = ret) :
    Words (s+8) ret x (localFrame s x) := by
  have bound := stack.1
  have upper : Inside Workspace (s+8) 56 := stack.sub 8 56 (by decide)
  have get : memLoad x.ram (s+8+48) 64 = ret := by simpa [BitVec.add_assoc] using fetch
  apply (saved_words upper get).frame upper
  apply (local_frame stack x).mono
  intro p hp
  unfold Window at hp ⊢
  rw [show (s+8).toNat = s.toNat+8 from addr_sum _ 8 (by omega)] at hp
  omega

theorem branch (stack : Inside Workspace s 64) (h : Pushed Kind.string.entry (s+8) x y) :
    Cert 5 y (Start s x) := by
  have area : Inside Workspace s 8 := by simpa using stack.sub 0 8 (by decide)
  have pc : y.pc = 0x205dbd := h.pc
  have off : y.regs[4] - 8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel s 8
  have base : y.regs[5] = s+48 := by simpa [BitVec.add_assoc] using h.bp
  have a := h.regs 0 (by decide) (by decide)
  have c := h.regs 1 (by decide) (by decide)
  have d := h.regs 6 (by decide) (by decide)
  have test (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  apply Cert.atPc pc
  direct_step ip205dbd
  · rw [off]
    exact area
  wide_step ip205dbe
  · simpa [base,BitVec.add_assoc] using area
  reg_step ip205dc2 with [off,base,BitVec.add_assoc]
  reg_step ip205dc9 with [c]
  direct_jcc32 ip205dcc to 0x205e64 else 0x205dd2
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [test]
  · simp
  · simp [base]
  · simp
  · intro j hj keep
    simp at keep
    obtain ⟨aa,sp,bp⟩ := keep
    simp [Ne.symm aa,Ne.symm sp]
    exact h.regs _ hj (by simp [sp,bp])
  · simp [localFrame,h.mem,a,d]

theorem start (pc : x.pc = 0x205db0) (sp : x.regs[4] = s+56)
    (stack : Inside Workspace s 64) : Cert 12 x (Start s x) := by
  have sp' : x.regs[4] = (s+8)+48 := by simpa [BitVec.add_assoc] using sp
  exact (save .string pc sp' (stack.sub 8 56 (by decide))).bind fun _ h => branch stack h

structure Back (s ret : Addr) (x y z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = s+64
  bx : z.regs[3] = x.regs[3]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  bp : z.regs[5] = x.regs[5]
  regs : KeepsRegs [3,4,5,12,13,14,15] y.regs z.regs
  mem : z.ram = y.ram

theorem finish (pc : y.pc = 0x205e64) (sp : y.regs[4] = s) (stack : Inside Workspace s 64)
    (low : ret.toNat < 2^30) (w : Words (s+8) ret x y.ram) : Cert 8 y (Back s ret x y) := by
  apply Cert.atPc pc
  direct_step ip205e64
  refine Cert.weaken (restore .string rfl ?_ (stack.sub 8 56 (by decide)) low w) ?_
  · simp [Form.add_value,sp]
  intro t r
  refine ⟨r.pc,?_,r.bx,r.r12,r.r13,r.r14,r.r15,r.bp,?_,r.mem⟩
  · simpa [BitVec.add_assoc] using r.sp
  intro j hj keep
  rw [r.regs j hj keep]
  have ne : j ≠ 4 := fun e => keep (by simp [e])
  simp [Ne.symm ne]

structure Empty (s ret : Addr) (x z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = s+64
  result : z.regs[0] = 0xffffffffffffffea
  regs : KeepsRegs [0,4] x.regs z.regs
  frame : Frame (fun p => ¬ Window s.toNat 56 p) x.ram z.ram

theorem zero (pc : x.pc = 0x205db0) (sp : x.regs[4] = s+56)
    (stack : Inside Workspace s 64) (fetch : memLoad x.ram (s+56) 64 = ret)
    (low : ret.toNat < 2^30) (len : x.regs[1] = 0) : Cert 20 x (Empty s ret x) := by
  refine Cert.bind (m := 8) (start pc sp stack) ?_
  intro u h
  have endPC : u.pc = 0x205e64 := by simpa [len] using h.pc
  have w : Words (s+8) ret x u.ram := h.mem.symm ▸ words stack fetch
  refine (finish endPC h.sp stack low w).weaken ?_
  intro v b
  refine ⟨b.pc,b.sp,(b.regs 0 (by decide) (by decide)).trans h.result,?_,?_⟩
  · intro j hj keep
    by_cases bx : j = 3
    · subst j; exact b.bx
    by_cases bp : j = 5
    · subst j; exact b.bp
    by_cases r12 : j = 12
    · subst j; exact b.r12
    by_cases r13 : j = 13
    · subst j; exact b.r13
    by_cases r14 : j = 14
    · subst j; exact b.r14
    by_cases r15 : j = 15
    · subst j; exact b.r15
    simp at keep
    exact (b.regs _ hj (by simp [bx,keep.2,bp,r12,r13,r14,r15])).trans
      (h.regs _ hj (by simp [keep.1,keep.2,bp]))
  · rw [b.mem,h.mem]
    exact frame stack x

end Kernel.Proofs.Direct.UserCopy.Str
