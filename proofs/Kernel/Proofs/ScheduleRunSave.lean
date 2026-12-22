import Kernel.Proofs.ScheduleRunFrame

namespace Kernel.Proofs.Direct.Schedule
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def saveBase (x : View) := memStore x.ram 0x123ff10 x.regs[5]

structure Saving (i : Fin 16) (x : View) (k : Nat) (y : View) : Prop where
  pc : y.pc = if k = 22 then 0x2020d5 else 0x2020c0
  index : y.regs[0] = bump k
  sp : y.regs[4] = 0x123ff10
  src : y.regs[6] = stackTF
  dst : y.regs[7] = procAddr i
  keep : KeepsRegs [0,1,4,5] x.regs y.regs
  copy : Copied stackTF (procTF i) (saveBase x) k y.ram

variable {x y : View} {i : Fin 16} {k : Nat}

theorem save_entry (pc : x.pc = 0x2020b0) (sp : x.regs[4] = 0x123ff18)
    (src : x.regs[6] = stackTF) (dst : x.regs[7] = procAddr i) :
    Cert 4 x (Saving i x 0) := by
  apply Cert.atPc pc
  schedule_save [sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [Form.xor_self,bump]
  · simp [sp]
  · simp [src]
  · simp [dst]
  · intro j hj free
    simp at free
    obtain ⟨a,_,b,c⟩ := free
    simp [Ne.symm a,Ne.symm b,Ne.symm c]
  · simp only [sp]
    exact Copied.empty _ _ _

theorem save_addr (i : Fin 16) (k : Nat) :
    procAddr i + BitVec.ofNat 64 (8*k) + 0x200#64 = cell (procTF i) k := by
  change procAddr i + BitVec.ofNat 64 (8*k) + 0x200 = _
  unfold cell procTF
  rw [BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 (8*k)),← BitVec.add_assoc]

theorem save_cycle (hk : k < 22) (h : Saving i x k y) :
    Cert 5 y (Saving i x (k+1)) := by
  have pc : y.pc = 0x2020c0 := h.pc.trans (ite_eq_right (Nat.ne_of_lt hk))
  have area := (procTF_inside i).sub (8*k) 8 (by omega)
  have access := stackTF_inside.sub (8*k) 8 (by omega)
  have sep : Separate stackTF 176 (procTF i) 176 := by
    unfold Separate stackTF
    rw [procTF_nat]
    simp only [BitVec.reduceToNat]
    omega
  apply Cert.atPc pc
  wide_step ip2020c0
  · simp only [h.src,h.index,scaled]
    exact access
  wide_step ip2020c4
  · simp only [h.dst,h.index,scaled]
    rw [save_addr]
    exact area
  reg_step ip2020cc with [h.index,bump_next]
  direct_step ip2020cf
  direct_jcc ip2020d3 to 0x2020c0 else 0x2020d5
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact bump_branch (limit := 22) (k+1) hk (by decide) 0x2020c0 0x2020d5
  · simp
  · simp [h.sp]
  · simp [h.src]
  · simp [h.dst]
  · intro j hj free
    have h0 : 0 ≠ j := fun e => free (by simp [e])
    have h1 : 1 ≠ j := fun e => free (by simp [e])
    simp [h0,h1]
    exact h.keep j hj free
  · simp only [h.src,h.dst,scaled]
    rw [save_addr]
    exact h.copy.step hk sep stackTF_inside.2.1 stackTF_inside.1

structure Saved (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x200ca6
  sp : y.regs[4] = 0x123ff20
  keep : KeepsRegs [0,1,4] x.regs y.regs
  words : ∀ j, j < 22 → WordAt y.ram (cell (procTF i) j) (memLoad x.ram (cell stackTF j) 64)
  frame : Frame (fun p => OutsideTF (procTF i) p ∧ ¬Window 0x123ff10 8 p) x.ram y.ram

theorem save_exit (h : Saving i x 22 y) (ret : memLoad x.ram 0x123ff18 64 = 0x200ca6) :
    Cert 2 y (Saved i x) := by
  have safe : Inside (OutsideTF (procTF i)) 0x123ff10 16 := by
    refine ⟨by decide,by decide,?_⟩
    unfold OutsideTF Window
    rw [procTF_nat]
    simp only [BitVec.reduceToNat]
    intros; omega
  have bp : memLoad y.ram 0x123ff10 64 = x.regs[5] := by
    rw [h.copy.frame.load (a := 0x123ff10) (n := 64) (by simpa using safe.sub 0 8 (by decide))]
    exact word64_at _ _ _
  have caller : memLoad y.ram 0x123ff18 64 = 0x200ca6 := by
    rw [h.copy.frame.load (a := 0x123ff18) (n := 64) (by simpa using safe.sub 8 8 (by decide))]
    unfold saveBase
    rw [read_past _ _ _ _ _ (by decide),ret]
  apply Cert.atPc (h.pc.trans (ite_eq_left rfl))
  direct_step ip2020d5
  · direct_guard [h.sp]
  refine Cert.retTo ip2020d6 0x200ca6 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [h.sp]
  · simp [h.sp]
    exact caller
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp [h.sp]
  · intro j hj free
    by_cases hb : j = 5
    · subst j
      simp [h.sp]
      exact bp
    · have h4 : 4 ≠ j := fun e => free (by simp [e])
      simp [h4,Ne.symm hb]
      exact h.keep j hj (by simp at free; simp [free,hb])
  · intro j hj
    have bound : (cell stackTF j).toNat = 0x123ff50 + 8*j :=
      addr_sum _ _ (by simp [stackTF]; omega)
    have rd : memLoad (saveBase x) (cell stackTF j) 64 =
        memLoad x.ram (cell stackTF j) 64 :=
      read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)
    rw [← rd]
    exact h.copy.words _ hj
  · refine Frame.trans (m' := saveBase x) ?_ (h.copy.frame.mono fun _ a => a.1)
    exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide)
      fun p hp lo hi => hp.2 ⟨lo,hi⟩

theorem Saved.other_rax {j : Fin 16} (h : Saved i x y) (ne : i ≠ j) :
    memLoad y.ram (procTF j + 112) 64 = memLoad x.ram (procTF j + 112) 64 := by
  apply h.frame.load
  have diff : i.val ≠ j.val := fun e => ne (Fin.ext e)
  have bound := procTF_nat j
  have off : (procTF j + 112).toNat = (procTF j).toNat + 112 :=
    addr_sum (procTF j) 112 (by omega)
  unfold Inside OutsideTF Window
  rw [off,procTF_nat i]
  exact ⟨by omega,by omega,fun _ _ _ => by omega⟩

theorem proc_save_tf (pc : x.pc = 0x2020b0) (sp : x.regs[4] = 0x123ff18)
    (src : x.regs[6] = stackTF) (dst : x.regs[7] = procAddr i)
    (ret : memLoad x.ram 0x123ff18 64 = 0x200ca6) : Cert 116 x (Saved i x) :=
  (save_entry pc sp src dst).bind (m := 112) fun _ h =>
    (Cert.iterate (Saving i x) (fun lt => save_cycle lt) 22 rfl h).bind (m := 2)
      fun _ q => save_exit q ret

end Kernel.Proofs.Direct.Schedule
