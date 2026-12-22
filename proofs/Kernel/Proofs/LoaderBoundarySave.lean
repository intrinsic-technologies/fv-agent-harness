import Kernel.Proofs.LoaderBoundaryLogRules
import Kernel.Proofs.ScheduleRunSlotSave

namespace Kernel.Proofs.Direct.SlotModel.LoaderBoundary
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule
open Direct.LoaderBoundary (LogCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {k : Nat} {x y : View}

theorem logFrameWord (i : Fin 16) (hk : k < 22) (v : Addr) :
    NicExec.SafeJournal (Write.store (cell (procTF i) k) v).journal := by
  have p := procTF_nat i
  have low : (cell (procTF i) k).toNat = (procTF i).toNat + 8*k :=
    addr_sum _ _ (by omega)
  apply LogCert.beforeMac
  omega

theorem logSavePrologue (pc : x.pc = 0x2020b0) (sp : x.regs[4] = 0x123ff18)
    (src : x.regs[6] = stackTF) (dst : x.regs[7] = procAddr i) :
    LogCert Site 4 x (Saving i x 0) := by
  apply LogCert.atPc pc
  slot_log_step SlotModel.Schedule.ip2020b0 with [sp]
  · slot_guard [sp]
  slot_log_step SlotModel.Schedule.ip2020b1 with [sp]
  slot_log_step SlotModel.Schedule.ip2020b4 with [sp]
  slot_log_step SlotModel.Schedule.ip2020b6 with [sp,Direct.Form.nop]
  apply LogCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [bump]
  · simp
  · simp [src]
  · simp [dst]
  · intro j hj free
    simp at free
    obtain ⟨a,_,b,c⟩ := free
    simp [Ne.symm a,Ne.symm b,Ne.symm c]
  · exact Copied.empty _ _ _

theorem logCopyWord (hk : k < 22) (h : Saving i x k y) :
    LogCert Site 5 y (Saving i x (k+1)) := by
  have pc : y.pc = 0x2020c0 := h.pc.trans (ite_eq_right (Nat.ne_of_lt hk))
  have area := (SlotModel.Schedule.procTF_inside i).sub (8*k) 8 (by omega)
  have access := stackTF_inside.sub (8*k) 8 (by omega)
  have sep : Separate stackTF 176 (procTF i) 176 := by
    unfold Separate stackTF
    rw [procTF_nat]
    simp only [BitVec.reduceToNat]
    omega
  apply LogCert.atPc pc
  slot_log_step SlotModel.Schedule.ip2020c0 with []
  · simp only [h.src,h.index,scaled]
    exact access
  slot_log_step SlotModel.Schedule.ip2020c4 with []
  · simp only [h.dst,h.index,scaled]
    rw [save_addr]
    exact area
  · simp only [h.dst,h.index,scaled]
    rw [save_addr]
    exact logFrameWord i hk _
  slot_log_step SlotModel.Schedule.ip2020cc with [h.index,bump_next]
  slot_log_step SlotModel.Schedule.ip2020cf with []
  refine LogCert.jcc SlotModel.Schedule.ip2020d3 0x2020c0 0x2020d5 (by decide +kernel) rfl (by decide) rfl ?_
  apply LogCert.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · change (if condHolds 5 (StatusFlags.ofRFLAGS ((cmpSpec (bump (k+1)) (bump 22)).store y.flags))
        then (0x2020c0 : Addr) else 0x2020d5) = _
    rw [StatusFlags.ofRFLAGS_store]
    exact bump_branch (limit := 22) (k+1) hk (by decide) 0x2020c0 0x2020d5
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

theorem logSaveReturn (h : Saving i x 22 y) (ret : memLoad x.ram 0x123ff18 64 = 0x200ca6) :
    LogCert Site 2 y (Saved i x) := by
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
  apply LogCert.atPc (h.pc.trans (ite_eq_left rfl))
  slot_log_step SlotModel.Schedule.ip2020d5 with []
  · direct_guard [h.sp]
  refine LogCert.retTo SlotModel.Schedule.ip2020d6 0x200ca6 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [h.sp]
  · simp [h.sp]
    exact caller
  apply LogCert.done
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

theorem logSaveFrame (pc : x.pc = 0x2020b0) (sp : x.regs[4] = 0x123ff18)
    (src : x.regs[6] = stackTF) (dst : x.regs[7] = procAddr i)
    (ret : memLoad x.ram 0x123ff18 64 = 0x200ca6) : LogCert Site 116 x (Saved i x) :=
  (logSavePrologue pc sp src dst).bind (k := 112) fun _ h =>
    (LogCert.iterate (Saving i x) (fun lt => logCopyWord lt) 22 rfl h).bind (k := 2)
      fun _ q => logSaveReturn q ret

end Kernel.Proofs.Direct.SlotModel.LoaderBoundary
