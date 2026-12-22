import Kernel.Proofs.ProcRecoveryLoadLookup

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Clipped (i : Fin 16) (s done len va filesz : Addr) (y z : View) : Prop
    extends Cursor i s done z where
  pc : z.pc = if filesz.toNat ≤ done.toNat then 0x206370 else 0x2063ee
  pa : z.regs[0] = physical i (done+va)
  bytes : z.regs[13] = pageChunk (done+va) (len-done)
  file : z.regs[3] = filesz-done
  frame : Frame (offLookup s) y.ram z.ram

variable {i : Fin 16} {s src info done len va filesz : Addr} {x y z : View}

theorem physical_nat (i : Fin 16) (v : Small va) :
    (physical i va).toNat = (c6iMetalLayout.slotBase i).toNat + (va.toNat-0x100000000) := by
  have bound : (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i ≤ 256 * 2^30 :=
    (c6iMetalLayout_slotBounds i).2.1
  unfold Small at v
  unfold physical
  rw [BitVec.toNat_add,BitVec.toNat_sub_of_le
    (by rw [BitVec.le_def]; change 0x100000000 ≤ va.toNat; exact v.1)]
  simp only [BitVec.reduceToNat]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem physical_high (i : Fin 16) (v : Small va) : 2^32 ≤ (physical i va).toNat := by
  have : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  rw [physical_nat i v]
  omega

theorem physical_nonzero (i : Fin 16) (v : Small va) : physical i va ≠ 0#64 := by
  have h := physical_high i v
  intro eq
  rw [eq] at h
  exact (by decide : ¬ 2^32 ≤ (0#64).toNat) h

theorem Caller.offLookup (h : Caller i s src info x) (k : Nat)
    (small : k ≤ 112) : Inside (Load.offLookup s) (s-bump k) 8 := by
  have area := h.stackInput k (by omega)
  have := h.below k (by omega)
  have := h.low
  refine ⟨area.1,area.2.1,?_⟩
  intro p a b bad
  unfold Window at bad
  omega

theorem clip (h : Caller i s src info x) (a : Resolved i s done len va y z)
    (small : Small (done+va)) (fs : memLoad y.ram (s-96) 64 = filesz) :
    Cert 10 z (Clipped i s done len va filesz y) := by
  have read : memLoad z.ram (s-96#64) 64 = filesz :=
    (a.frame.load (n := 64) (h.offLookup 96 (by decide))).trans fs
  have off : s+0xffffffffffffffa0#64 = s-96 := by bv_omega
  have nz (af : Bool) :
      condHolds 4#4 (testSpec af (physical i (done+va)) (physical i (done+va))) = false :=
    (Form.test_equal _ _).trans (beq_eq_false_iff_ne.mpr (physical_nonzero i small))
  apply Cert.atPc a.pc
  reg_step ip2063c6 with [Form.test64,a.pa]
  direct_jcc32 ip2063c9 to 0x206470 else 0x2063cf
  refine Cert.atPc (pc := 0x2063cf) ?_ ?_
  · apply ite_eq_right
    exact Bool.eq_false_iff.mp (nz _)
  reg_step ip2063cf with [PrepMemory.andImm32,UserMap.and_value,a.cur]
  extra_step ip2063d5 with []
  reg_step ip2063db with [UserMap.sub64,UserMap.sub_value]
  reg_step ip2063de with [Form.cmp64,a.left]
  reg_step ip2063e1 with [a.left]
  read_step ip2063e5 with [a.bp,off,read]
  · exact h.stackInput 96 (by decide)
  reg_step ip2063e9 with [UserMap.sub64,UserMap.sub_value,a.progress]
  direct_jcc ip2063ec to 0x206370 else 0x2063ee
  apply Cert.done
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_,?_,?_,?_,a.frame⟩
  · simpa using a.sp
  · simpa using a.bp
  · simpa using a.proc
  · simpa using a.progress
  · change (if condHolds 6 (subSpec filesz done).2 then _ else _) = _
    simp only [zero_fill_iff]
    by_cases b : filesz.toNat ≤ done.toNat <;> simp [b]
  · simpa using a.pa
  · simp [pageChunk]
  · simp

end Kernel.Proofs.Direct.ProcRecovery.Load
