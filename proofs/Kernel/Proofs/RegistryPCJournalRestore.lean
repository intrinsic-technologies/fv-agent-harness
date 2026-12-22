import Kernel.Proofs.RegistryPCJournalRule
import Kernel.Proofs.ScheduleRunSanitize

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.Schedule (stackTF procTF cell procTF_nat)
open Direct.SlotModel.Schedule (Restoring Consumed stride mode_inside mode_addr
  stack_inside AtFrame flagsRam)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {i : Fin 16} {k : Nat} {m : Ram}

theorem stackWord (hk : k < 22) (v : Addr) :
    Avoids kept (Write.store (cell stackTF k) v).journal := by
  have a : (cell stackTF k).toNat = 0x123ff50 + 8*k :=
    addr_sum stackTF (8*k) (by change 0x123ff50 + 8*k < 2^64; omega)
  exact above (by omega) (by omega)

theorem Checked.SlotModel.Schedule.restore_cycle (hk : k < 22) (h : Restoring i x k y) :
    Journal.Cert 5 y (Restoring i x (k+1)) := by
  have pc : y.pc = 0x201fd0 := h.pc.trans (ite_eq_right (Nat.ne_of_lt hk))
  have access : Inside Inputs (procTF i) 176 :=
    (Direct.Schedule.procTF_inside i).mono (fun _ hp => .inl hp)
  have sep : Separate (procTF i) 176 stackTF 176 := by
    unfold Separate stackTF
    rw [procTF_nat]
    simp only [BitVec.reduceToNat]
    omega
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ Direct.SlotModel.Schedule.ip201fd0 rfl Mx.unchanged)
    with [h.src,h.index,scaled]
  · exact access.sub (8*k) 8 (by omega)
  slot_avoid_step (Mx.mark _ _ Direct.SlotModel.Schedule.ip201fd4 rfl Mx.unchanged)
    with [h.dst,h.index,scaled]
  · exact stack_inside.sub (8*k) 8 (by omega)
  · exact stackWord hk _
  slot_avoid_step (Mx.mark _ _ Direct.SlotModel.Schedule.ip201fd8 rfl Mx.unchanged)
    with [h.index,bump_next]
  slot_avoid_step (Mx.mark _ _ Direct.SlotModel.Schedule.ip201fdb rfl Mx.unchanged)
    with [h.index,bump_next]
  refine AvoidCert.jcc (Mx.mark _ _ Direct.SlotModel.Schedule.ip201fdf rfl Mx.unchanged)
    0x201fd0 0x201fe1 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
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

theorem Checked.SlotModel.Schedule.consume (pc : x.pc = 0x201fe1) (r12 : x.regs[12] = stride i) :
    Journal.Cert 2 x (Consumed i x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ Direct.SlotModel.Schedule.ip201fe1 rfl Mx.unchanged)
    with [Direct.RandomRun.load32X,r12,mode_addr]
  · exact (mode_inside i).mono fun _ => SlotModel.Workspace.input
  slot_avoid_step (Mx.mark _ _ Direct.SlotModel.Schedule.ip201fe9 rfl Mx.unchanged)
    with [SlotModel.Form.storeImm32,r12,mode_addr]
  · exact mode_inside i
  · exact mode i _
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  all_goals simp

theorem Checked.SlotModel.Schedule.sanitize (h : AtFrame m 0x207191 x) :
    Journal.Cert 4 x (AtFrame (flagsRam m) 0x2071ab) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ Direct.SlotModel.Schedule.ip207191 rfl Mx.unchanged) with [h.sp,h.ram]
  · slot_guard [h.sp]
  slot_avoid_step (Mx.mark _ _ Direct.SlotModel.Schedule.ip207199 rfl Mx.unchanged)
    with [Direct.UserAlloc.andRaxImm32,Direct.UserAlloc.and_value]
  slot_avoid_step (Mx.mark _ _ Direct.SlotModel.Schedule.ip20719f rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ Direct.SlotModel.Schedule.ip2071a3 rfl Mx.unchanged) with [h.sp,h.ram]
  · slot_guard [h.sp]
  · exact above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_⟩
  · simp [h.sp]
  · rfl

registry_journal SlotModel.Schedule.schedule_return
registry_journal SlotModel.Schedule.initial_return

end Kernel.Proofs.Registry.PC.Journal
