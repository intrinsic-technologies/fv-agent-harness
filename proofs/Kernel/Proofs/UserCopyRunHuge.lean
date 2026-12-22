import Kernel.Proofs.UserCopyRunTables
import Kernel.Proofs.IngressRunGuard
import Kernel.Proofs.PrepCertExtra

namespace Kernel.Proofs.Direct.UserCopy.Leaf
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3400000

theorem ip207dbe : Site 0x207dbe (IngressFilter.cmpRax 0x48 0x4000001) :=
  ⟨IngressFilter.cmpRax_ok _ _ (by unfold RexWPrefix; decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207dc4 : Site 0x207dc4 (Form.jcc 2 0x21) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip207dcc : Site 0x207dcc (Form.shr64 0x48 0xe8 0x15) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207dd0 : Site 0x207dd0 (IngressFilter.cmpRax 0x48 0x4000) :=
  ⟨IngressFilter.cmpRax_ok _ _ (by unfold RexWPrefix; decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207e2c : Site 0x207e2c (PrepCert.Form.xor32X 0x45 0xc0) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

def cap (i : Fin 16) : Addr := (bump (UserImage.hugePages i) <<< 21) + 0x200000000

theorem cap_limit (i : Fin 16) : (cap i).toNat ≤ limit true := by
  have b := UserImage.hugePages_bound i
  rw [cap,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,bump,BitVec.toNat_ofNat]
  refine Nat.le_trans (Nat.mod_le _ _) ?_
  refine Nat.le_trans ?_ (show 16384 * 2^21 + 0x200000000 ≤ limit true by decide)
  exact Nat.add_le_add (Nat.le_trans (Nat.mod_le _ _)
    (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mod_le _ _) b))) (by decide)

structure Sized (i : Fin 16) (s : Addr) (x y : View) : Prop extends Selected s x y where
  pc : y.pc = 0x207de7
  start : y.regs[8] = 0x200000000
  bound : y.regs[9] = cap i

variable {s ret : Addr} {x y : View} {i : Fin 16}

theorem capacity (pc : y.pc = 0x207da9) (a : Selected s x y)
    (index : x.regs[7] = bump i.val) (data : UserMap.LayoutWords y.ram) :
    Cert 12 y (Sized i s x) := by
  have input := UserImage.size_input i
  have mov := SlotInit.move_low (k := i.val) (by omega)
  have slot : y.regs[7] = bump i.val := by rw [a.slot,index,mov]
  have root : memLoad y.ram (0x20d0a0#64 + BitVec.ofNat 64 (8*i.val)) 64 = bump (c6iMetalLayout.slotSize i) := (data.size i).read
  have ok : condHolds 2#4 (cmpSpec (bump (c6iMetalLayout.slotSize i)) 0x4000001#64) = false := by
    have nonempty := UserImage.slot_nonempty i
    change (!(condHolds 2#4 (cmpSpec (bump (c6iMetalLayout.slotSize i)) 0x4000001#64))) = true at nonempty
    simpa using nonempty
  have shl (old : StatusFlags) (of af : Bool) (n : Nat) (v : Addr) :
      (shlSpec old of af n v).1 = v <<< n := rfl
  apply Cert.atPc pc
  leaf_large_base [slot,UserImage.size_address,root]
  reg_step ip207dbe with [IngressFilter.cmpRax]
  direct_jcc ip207dc4 to 0x207de7 else 0x207dc6
  simp only [ok,Bool.false_eq_true,ite_false]
  reg_step ip207dc6 with [addRax]
  reg_step ip207dcc with [shl]
  reg_step ip207dd0 with [IngressFilter.cmpRax]
  leaf_large_size [shl]
  apply Cert.done
  refine ⟨⟨⟨?_,a.mem,?_⟩,?_,?_,?_,?_⟩,rfl,?_,?_⟩
  · simp [a.sp]
  · intro j hj free
    have eq := a.regs j hj free
    simp at free
    simp (disch := omega) [eq]
  · simp [a.va]
  · simp [a.endVA]
  · simp [a.mode]
  · simp [a.slot]
  · simp
  · simp
    exact congrArg (fun w : Addr => (w <<< 21) + 0x200000000) (UserImage.clamp i)

structure Rejected (s : Addr) (x y : View) : Prop extends Selected s x y where
  ax : y.regs[0] = 0xfffffffffffffff2

theorem lower (h : Sized i s x y) :
    Cert 3 y (fun z => Rejected s x z ∧ z.regs[9] = cap i ∧
      z.pc = if x.regs[6].toNat < origin true then 0x207e84 else 0x207df7) := by
  have below (a b : Addr) : condHolds 2#4 (cmpSpec a b) = decide (a.toNat < b.toNat) :=
    PrepParams.cmp_jb _ _
  apply Cert.atPc h.pc
  leaf_large_below [h.start,h.va]
  apply Cert.done
  refine ⟨⟨⟨⟨?_,h.mem,?_⟩,?_,?_,?_,?_⟩,?_⟩,?_,?_⟩
  case refine_2 =>
    intro j hj free
    have eq := h.regs j hj free
    simp at free
    simp (disch := omega) [eq]
  all_goals simp [h.sp,h.va,h.endVA,h.mode,h.slot,h.bound,below,origin]

theorem upper (pc : y.pc = 0x207df7) (h : Rejected s x y) (bound : y.regs[9] = cap i) :
    Cert 2 y (fun z => Rejected s x z ∧
      z.pc = if (cap i).toNat < x.regs[2].toNat then 0x207e84 else 0x207e00) := by
  have below (a b : Addr) : condHolds 2#4 (cmpSpec a b) = decide (a.toNat < b.toNat) :=
    PrepParams.cmp_jb _ _
  apply Cert.atPc pc
  leaf_large_above [h.endVA,bound]
  apply Cert.done
  exact ⟨⟨⟨⟨h.sp,h.mem,h.regs⟩,h.va,h.endVA,h.mode,h.slot⟩,h.ax⟩,by simp [below]⟩

theorem large_table (pc : y.pc = 0x207e00) (a : Rejected s x y)
    (index : x.regs[7] = bump i.val) (data : UserMap.LayoutWords y.ram) :
    Cert 8 y (fun z => Table true i s x z ∧ z.pc = modePC true ∧ z.regs[1] = x.regs[1]) := by
  have input := SlotInit.slot_input i
  have mov := SlotInit.move_low (k := i.val) (by omega)
  have low := SlotInit.high i (p := 35) (by decide)
  simp [SlotMap.table] at low
  have slot : y.regs[7] = bump i.val := by rw [a.slot,index,mov]
  have root : memLoad y.ram (0x20d120#64 + BitVec.ofNat 64 (8*i.val)) 64 = c6iMetalLayout.slotPml4 i := (data.slot i).read
  apply Cert.atPc pc
  leaf_large_table [slot,SlotInit.slot_add,root,low,SlotInit.shr_z]
  reg_step ip207e2c with [PrepCert.Form.xor32X]
  apply Cert.done
  refine ⟨⟨⟨?_,a.mem,?_⟩,?_,?_,?_,?_,?_⟩,rfl,?_⟩
  · simp [a.sp]
  · intro j hj free
    have eq := a.regs j hj free
    simp at free
    simp (disch := omega) [eq]
  · simp [a.va]
  · simp [a.endVA]
  · simp [base,SlotMap.table]
  · simpa using a.ax
  · intro; simp
  · simp [a.mode]

end Kernel.Proofs.Direct.UserCopy.Leaf
