import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.ProcRecovery.Rd64

open X86 X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem ip206240 : Site 0x206240 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206241 : Site 0x206241 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206244 : Site 0x206244 (Form.load64 0x48 0 (.base 7 .none)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip206247 : Site 0x206247 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip206248 : Site 0x206248 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

structure Caller (s ret a : Addr) (x : View) : Prop where
  pc : x.pc = 0x206240
  sp : x.regs[4] = s + 8
  arg : x.regs[7] = a
  area : Inside Inputs a 8
  stack : Inside Workspace s 16
  apart : Separate s 8 a 8
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (s + 8) 64 = ret

structure Post (s ret a : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s + 16
  rax : y.regs[0] = memLoad x.ram a 64
  regs : KeepsRegs [0,4] x.regs y.regs
  flags : y.flags = x.flags
  mem : y.ram = memStore x.ram s x.regs[5]

variable {s ret a : Addr} {x : View}

theorem run (h : Caller s ret a x) : Cert 5 x (Post s ret a x) := by
  have off : x.regs[4] - 8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel _ _
  have top : Inside Workspace s 8 :=
    ⟨by have := h.stack.1; omega, h.stack.2.1, fun p lo hi => h.stack.2.2 p lo (by omega)⟩
  have saved : Inside Inputs s 8 := top.mono fun _ => .inl
  have second : Inside Inputs (s + 8) 8 :=
    (h.stack.sub 8 8 (by decide)).mono fun _ => .inl
  have get : memLoad (memStore x.ram s x.regs[5]) (s + 8) 64 = ret := by
    rw [read_past _ _ _ _ _ ?_, h.fetch]
    have limit := h.stack.1
    unfold Separate
    rw [show (s+8).toNat = s.toNat + 8 from addr_sum _ 8 (by omega)]
    omega
  have past : memLoad (memStore x.ram s x.regs[5]) a 64 = memLoad x.ram a 64 :=
    read_past x.ram s x.regs[5] a 64 h.apart
  apply Cert.atPc h.pc
  direct_step ip206240
  · rw [off]; exact top
  direct_step ip206241
  wide_step ip206244
  · rw [h.arg]; exact h.area
  direct_step ip206247
  · rw [off]; exact saved
  refine Cert.retTo ip206248 ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,off] using second
  · simpa [View.sp,View.reg,off] using get
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl,?_⟩
  · simp [View.put,View.sp,View.reg,off,BitVec.add_assoc]
  · simp [View.put,off,h.arg,past]
  · intro j hj keep
    simp at keep
    obtain ⟨na,sp⟩ := keep
    by_cases bp : j = 5
    · subst j
      simp [View.put,off,word64_at]
    · simp [View.put,Ne.symm sp,Ne.symm bp,Ne.symm na]
  · simp [off]

inductive ReadAt : Addr → Addr → Prop where
  | offset : ReadAt 0x206016 0x6295a0
  | entry : ReadAt 0x206040 0x629598
  | segment (i : Fin 16) :
      ReadAt 0x2060e0 (0x6295c0 + BitVec.ofNat 64 (56 * i.val) + 16)

theorem atCall (site : ReadAt ret a) (low : 0x123fe10 ≤ s.toNat)
    (high : s.toNat ≤ 0x123fec0)
    (pc : x.pc = 0x206240) (sp : x.regs[4] = s + 8)
    (arg : x.regs[7] = a) (fetch : memLoad x.ram (s + 8) 64 = ret) :
    Cert 5 x (Post s ret a x) := by
  have within : 0x629580 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x629940 := by
    cases site with
    | offset | entry => decide
    | segment i =>
      have addr := addr_sum (0x6295c0 : Addr) (56 * i.val)
        (by simp only [BitVec.reduceToNat]; omega)
      simp only [BitVec.reduceToNat] at addr
      rw [BitVec.toNat_add, addr]
      simp only [BitVec.reduceToNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  refine run ⟨pc,sp,arg,?_,?_,?_,?_,fetch⟩
  · exact ⟨by omega, by omega, fun _ lo hi => .inl (.inl ⟨by omega,by omega⟩)⟩
  · exact ⟨by omega, by omega, fun _ lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩
  · unfold Separate
    omega
  · cases site <;> decide

theorem execve (site : ReadAt ret a)
    (pc : x.pc = 0x206240) (sp : x.regs[4] = 0x123fe18)
    (arg : x.regs[7] = a) (fetch : memLoad x.ram 0x123fe18 64 = ret) :
    Cert 5 x (Post 0x123fe10 ret a x) :=
  atCall site (by decide) (by decide) pc sp arg fetch

end Kernel.Proofs.Direct.ProcRecovery.Rd64
