import Kernel.Proofs.ProcessRunTrapSites
import Kernel.Proofs.ProcessRunCopyCalls
import Kernel.Proofs.ScheduleRunSlotSave

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.Direct.Schedule Kernel.Proofs.KernelObjects.Proc
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule ProcessRun.ip2014b0
slot_rule ProcessRun.ip2014b5
slot_rule ProcessRun.ip2014c0
slot_rule ProcessRun.ip2014c4
slot_rule ProcessRun.ip2014cc
slot_rule ProcessRun.ip2014cf
slot_rule ProcessRun.ip2014d3
slot_rule ProcessRun.ip2014d5

variable {p c : Fin 16} {x y : View} {k : Nat} {rs : Regs}

theorem tf_cell (i : Fin 16) (j : Nat) :
    entryAddr i + BitVec.ofNat 64 (8*(64+j)) = cell (procTF i) j := by
  rw [Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

theorem tf_dest (c : Fin 16) (k : Nat) (lt : k < 22) :
    forkOff c.val + BitVec.ofNat 64 (8*(64+k)) + 0x20d210#64 = cell (procTF c) k :=
  (ProcRecovery.fork_tf_field c (64+k) (by omega) (by omega)).1.trans (tf_cell c k)

theorem tf_separate (diff : p ≠ c) : Separate (procTF p) 176 (procTF c) 176 := by
  have ne : p.val ≠ c.val := fun eq => diff (Fin.ext eq)
  unfold Separate
  rw [procTF_nat,procTF_nat]
  omega

structure CopyingTF (p c : Fin 16) (x : View) (k : Nat) (y : View) : Prop where
  pc : y.pc = if k = 22 then 0x2014d5 else 0x2014c0
  index : y.regs[0] = bump (64+k)
  keep : KeepsRegs [0,1] x.regs y.regs
  copied : Copied (procTF p) (procTF c) x.ram k y.ram

theorem tf_start (pc : x.pc = 0x2014b0) : Cert 2 x (CopyingTF p c x 0) := by
  apply Cert.atPc pc
  slot_step ip2014b0 with []
  slot_step ip2014b5 with []
  apply Cert.done
  refine ⟨rfl,by simp [bump],?_,Copied.empty _ _ _⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1]

theorem tf_branch (k : Nat) (hk : k < 22) :
    (if condHolds 5 (cmpSpec (bump (64+k+1)) (bump 86))
      then 0x2014c0#64 else 0x2014d5) =
        if k+1 = 22 then 0x2014d5 else 0x2014c0 := by
  rw [bump_branch (limit := 86) _ (by omega) (by decide)]
  simp only [show 64+k+1 = 86 ↔ k+1 = 22 by omega]
  congr 1 <;> first | rfl | exact Subsingleton.elim _ _

theorem tf_step (diff : p ≠ c) (src : x.regs[3] = entryAddr p)
    (off : x.regs[12] = forkOff c.val) (hk : k < 22) (h : CopyingTF p c x k y) :
    Cert 5 y (CopyingTF p c x (k+1)) := by
  have pc : y.pc = 0x2014c0 := h.pc.trans (ite_eq_right (Nat.ne_of_lt hk))
  have bx := (h.keep 3 (by decide) (by decide)).trans src
  have r12 := (h.keep 12 (by decide) (by decide)).trans off
  have access := (Direct.Schedule.procTF_inside p).mono (Q := Inputs) (fun _ hp => .inl hp)
  have dest := tf_dest c k hk
  apply Cert.atPc pc
  slot_step ip2014c0 with [bx,h.index,scaled,tf_cell]
  · exact access.sub (8*k) 8 (by omega)
  slot_step ip2014c4 with [r12,h.index,scaled,dest]
  · exact (Schedule.procTF_inside c).sub (8*k) 8 (by omega)
  slot_step ip2014cc with [h.index,bump_next]
  slot_step ip2014cf with [h.index,bump_next]
  refine Cert.jcc ip2014d3 0x2014c0 0x2014d5 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨tf_branch k hk,?_,?_,?_⟩
  · simp [Nat.add_assoc]
  · intro j hj free
    have h0 : 0 ≠ j := fun e => free (by simp [e])
    have h1 : 1 ≠ j := fun e => free (by simp [e])
    simp [h0,h1]
    exact h.keep j hj free
  · exact h.copied.step hk (tf_separate diff) access.2.1 access.1

theorem tf_copy (diff : p ≠ c) (pc : x.pc = 0x2014b0)
    (src : x.regs[3] = entryAddr p) (off : x.regs[12] = forkOff c.val) :
    Cert 112 x (CopyingTF p c x 22) :=
  (tf_start (p := p) (c := c) pc).bind (m := 110) fun _ h =>
    Cert.iterate (CopyingTF p c x) (fun lt => tf_step diff src off lt) 22 rfl h

structure ChildTrap (p c : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x2014e1
  keep : KeepsRegs [0,1] x.regs y.regs
  zero : WordAt y.ram (procTF c + 112) 0
  words : ∀ j, j < 22 → j ≠ 14 → WordAt y.ram (cell (procTF c) j)
    (memLoad x.ram (cell (procTF p) j) 64)
  frame : Frame (OutsideTF (procTF c)) x.ram y.ram

theorem tf_rax : ∀ c : Fin 16, forkOff c.val + 0x20d480#64 = procTF c + 112 :=
  by decide +kernel

theorem tf_clear (h : CopyingTF p c x 22 y) (off : x.regs[12] = forkOff c.val) :
    Cert 1 y (ChildTrap p c x) := by
  have r12 := (h.keep 12 (by decide) (by decide)).trans off
  have bound := procTF_nat c
  have ax : (procTF c + 112#64).toNat = (procTF c).toNat + 112 := addr_sum _ 112 (by omega)
  apply Cert.atPc (pc := 0x2014d5) (h.pc.trans (ite_eq_left rfl))
  slot_step ip2014d5 with [r12,tf_rax]
  · exact (Schedule.procTF_inside c).sub 112 8 (by decide)
  apply Cert.done
  refine ⟨rfl,h.keep,WordAt.write _ _ _,?_,?_⟩
  · intro j hj diff
    have val : (cell (procTF c) j).toNat = (procTF c).toNat + 8*j := addr_sum _ _ (by omega)
    exact (h.copied.words j hj).past _ _ (by unfold Separate; omega)
  · refine Frame.afterWrite _ _ _ h.copied.frame (by omega) ?_
    intro a out lo hi
    exact out (by unfold Window; omega)

theorem fork_trap (diff : p ≠ c) (pc : x.pc = 0x2014b0)
    (src : x.regs[3] = entryAddr p) (off : x.regs[12] = forkOff c.val) :
    Cert 113 x (ChildTrap p c x) :=
  (tf_copy diff pc src off).bind (m := 1) fun _ h => tf_clear h off

theorem ChildTrap.roles (h : ChildTrap p c x y) : Frame RoleBytes x.ram y.ram := by
  apply h.frame.mono
  rintro q ⟨i,hq⟩
  unfold OutsideTF Window
  rw [procTF_nat]
  unfold Window at hq
  by_cases eq : i.val = c.val <;> omega

theorem ChildTrap.saved (h : ChildTrap p c x y) (s : ForkSaved rs x.ram) :
    ForkSaved rs y.ram := by
  apply s.frame
  refine h.frame.mono ?_
  intro q hq
  unfold OutsideTF Window
  rw [procTF_nat]
  unfold Window at hq
  omega

end Kernel.Proofs.Direct.SlotModel.ProcessRun
