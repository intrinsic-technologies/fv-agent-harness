import Kernel.Proofs.ScheduleRunFrame
import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

slot_rule Schedule.ip201fc1
slot_rule Schedule.ip201fc9
slot_rule Schedule.ip201fcb
slot_rule Schedule.ip201fd0
slot_rule Schedule.ip201fd4
slot_rule Schedule.ip201fd8
slot_rule Schedule.ip201fdb
slot_rule Schedule.ip201fdf

def stride (i : Fin 16) : Addr := BitVec.ofNat 64 (912*i.val)

theorem restore_addr (i : Fin 16) : stride i + 0x20d410#64 = procTF i := by
  apply BitVec.eq_of_toNat_eq
  rw [procTF_nat,BitVec.add_comm]
  exact addr_sum 0x20d410 (912*i.val) (by simp; omega)

theorem stack_inside : Inside Workspace stackTF 176 := by
  refine ⟨by decide,by decide,fun p lo hi => .inr (.inl ?_)⟩
  exact ⟨Nat.le_trans (by decide) lo,hi⟩

structure Restoring (i : Fin 16) (x : View) (k : Nat) (y : View) : Prop where
  pc : y.pc = if k = 22 then 0x201fe1 else 0x201fd0
  src : y.regs[0] = procTF i
  index : y.regs[1] = bump k
  dst : y.regs[3] = stackTF
  keep : KeepsRegs [0,1,2] x.regs y.regs
  copy : Copied (procTF i) stackTF x.ram k y.ram

variable {x y : View} {i : Fin 16} {k : Nat}

theorem restore_entry (pc : x.pc = 0x201fc1) (r12 : x.regs[12] = stride i)
    (tf : x.regs[3] = stackTF) : Cert 3 x (Restoring i x 0) := by
  apply Cert.atPc pc
  slot_step ip201fc1 with [r12,restore_addr]
  slot_step ip201fc9 with [r12,restore_addr]
  slot_step ip201fcb with [r12,restore_addr]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,Copied.empty _ _ _⟩
  · simp
  · simp [bump]
  · simp [tf]
  · intro j hj free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2.1]

theorem restore_cycle (hk : k < 22) (h : Restoring i x k y) :
    Cert 5 y (Restoring i x (k+1)) := by
  have pc : y.pc = 0x201fd0 := h.pc.trans (ite_eq_right (Nat.ne_of_lt hk))
  have access : Inside Inputs (procTF i) 176 :=
    (Direct.Schedule.procTF_inside i).mono (fun _ hp => .inl hp)
  have sep : Separate (procTF i) 176 stackTF 176 := by
    unfold Separate stackTF
    rw [procTF_nat]
    simp only [BitVec.reduceToNat]
    omega
  apply Cert.atPc pc
  slot_step ip201fd0 with [h.src,h.index,scaled]
  · exact access.sub (8*k) 8 (by omega)
  slot_step ip201fd4 with [h.dst,h.index,scaled]
  · exact stack_inside.sub (8*k) 8 (by omega)
  slot_step ip201fd8 with [h.index,bump_next]
  slot_step ip201fdb with [h.index,bump_next]
  refine Cert.jcc ip201fdf 0x201fd0 0x201fe1 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact bump_branch (limit := 22) (k+1) hk (by decide) 0x201fd0 0x201fe1
  · simp [h.src]
  · simp
  · simp [h.dst]
  · intro j hj free
    have h1 : 1 ≠ j := fun e => free (by simp [e])
    have h2 : 2 ≠ j := fun e => free (by simp [e])
    simp [h1,h2]
    exact h.keep j hj free
  · exact h.copy.step hk sep access.2.1 access.1

theorem restore_tf (pc : x.pc = 0x201fc1) (r12 : x.regs[12] = stride i)
    (tf : x.regs[3] = stackTF) : Cert 113 x (Restoring i x 22) :=
  (restore_entry pc r12 tf).bind (m := 110) fun _ h =>
    Cert.iterate (Restoring i x) (fun lt => restore_cycle lt) 22 rfl h

end Kernel.Proofs.Direct.SlotModel.Schedule
