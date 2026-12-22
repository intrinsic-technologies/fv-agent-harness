import Kernel.Proofs.ProcRecoveryTableSites
import Kernel.Proofs.ProcRecoveryRd64

namespace Kernel.Proofs.Direct.ProcRecovery.Table
open X86 X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure Stack (s : Addr) (x : View) : Prop where
  sp : x.regs[4] = s + 32
  low : 0x123fe00 ≤ s.toNat
  high : s.toNat ≤ 0x123feb0

structure Setup (s ret a : Addr) (x y : View) : Prop where
  pc : y.pc = 0x206240
  sp : y.regs[4] = s + 24
  arg : y.regs[7] = a
  regs : KeepsRegs [4,7] x.regs y.regs
  mem : y.ram = memStore x.ram (s+24) ret

def keep (s p : Addr) := ¬ Window (s.toNat+16) 16 p

structure Fetch (s ret a : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s + 32
  result : y.regs[0] = memLoad x.ram a 64
  regs : KeepsRegs [0,4,7] x.regs y.regs
  frame : Frame (keep s) x.ram y.ram

variable {s ret a : Addr} {x y : View}

theorem Stack.slot (h : Stack s x) : x.regs[4] - 8#64 = s + 24#64 := by
  rw [h.sp]; bv_omega

theorem Stack.store (h : Stack s x) : Inside Workspace (s+24) 8 := by
  have := h.low
  have := h.high
  exact Inside.plus (k := 24) (by omega) (by omega)
    (fun p lo hi => .inr (.inl ⟨by omega,by omega⟩))

theorem offsetArgs (h : Stack s x) (pc : x.pc = 0x20600c) :
    Cert 2 x (Setup s 0x206016 0x6295a0 x) := by
  apply Cert.atPc pc
  direct_step ip20600c
  direct_call ip206011 to 0x206240 return 0x206016
  · rw [h.slot]; exact h.store
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp [h.slot]
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [h.slot]

theorem entryArgs (h : Stack s x) (pc : x.pc = 0x206036) :
    Cert 2 x (Setup s 0x206040 0x629598 x) := by
  apply Cert.atPc pc
  direct_step ip206036
  direct_call ip20603b to 0x206240 return 0x206040
  · rw [h.slot]; exact h.store
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp [h.slot]
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [h.slot]

theorem finish (h : Stack s x) (c : Setup s ret a x y) (site : Rd64.ReadAt ret a) :
    Cert 5 y (Fetch s ret a x) := by
  have := h.low
  have := h.high
  have e : (s+16).toNat = s.toNat+16 := addr_sum s 16 (by omega)
  have f : (s+24).toNat = s.toNat+24 := addr_sum s 24 (by omega)
  have addr : a.toNat + 8 ≤ 0x629940 := by
    cases site with
    | offset | entry => decide
    | segment i =>
      have span := addr_sum (0x6295c0 : Addr) (56 * i.val)
        (by simp only [BitVec.reduceToNat]; omega)
      simp only [BitVec.reduceToNat] at span
      rw [BitVec.toNat_add,span]
      simp only [BitVec.reduceToNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have sp : y.regs[4] = s+16+8 := by simp [c.sp,BitVec.add_assoc]
  have rd : memLoad y.ram (s+16+8) 64 = ret := by
    rw [c.mem,BitVec.add_assoc]
    exact word64_at _ _ _
  have post := Rd64.atCall (s := s+16) site (by omega) (by omega) c.pc sp c.arg rd
  refine post.weaken fun z p => ⟨p.pc,?_,?_,?_,?_⟩
  · simp [p.sp,BitVec.add_assoc]
  · rw [p.rax,c.mem]
    exact read_past _ _ _ _ _ (by unfold Separate; omega)
  · intro j hj keep
    simp at keep
    obtain ⟨na,ns,nd⟩ := keep
    exact (p.regs j hj (by simp [na,ns])).trans (c.regs j hj (by simp [ns,nd]))
  · rw [p.mem]
    refine Frame.afterWrite _ _ _ ?_ (by omega) fun _ k lo hi => k ⟨by omega,by omega⟩
    rw [c.mem]
    exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
      fun _ k lo hi => k ⟨by omega,by omega⟩

theorem offset (h : Stack s x) (pc : x.pc = 0x20600c) :
    Cert 7 x (Fetch s 0x206016 0x6295a0 x) :=
  (offsetArgs h pc).bind (m := 5) fun _ c => finish h c .offset

theorem entry (h : Stack s x) (pc : x.pc = 0x206036) :
    Cert 7 x (Fetch s 0x206040 0x629598 x) :=
  (entryArgs h pc).bind (m := 5) fun _ c => finish h c .entry

end Kernel.Proofs.Direct.ProcRecovery.Table
