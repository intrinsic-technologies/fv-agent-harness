import Kernel.Proofs.ColdGuardFillCore
import Kernel.Proofs.SlotEntry

namespace Kernel.Proofs.Direct.ColdGuard.SlotInit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec SlotMap Kernel.Proofs.Direct.SlotInit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {s : Fin 16} {x y z t : View} {k : Nat}

theorem enter (h : Caller s x) : GuardCert 8 x (Entered s x) := by
  have mov := move_low (k := s.val) (by omega)
  have input := slot_input s
  apply GuardCert.atPc h.pc
  guard_step ip2050c0 with [h.sp]
  · direct_guard [h.sp]
  guard_step ip2050c1 with [h.sp]
  guard_step ip2050c4 with [h.sp]
  · direct_guard [h.sp]
  guard_step ip2050c6 with [h.sp]
  · direct_guard [h.sp]
  guard_step ip2050c7 with [h.sp,h.arg,mov,slot_add]
  guard_step ip2050c9 with [Form.load64,h.sp,h.arg,mov,slot_add]
  · direct_guard [h.sp,h.arg,mov,slot_add]
  guard_step ip2050d1 with [h.sp,h.arg,mov,slot_add]
  guard_step ip2050d8 with []
  apply GuardCert.done
  refine ⟨⟨rfl,?_,?_,?_,KeepsRegs.refl _ _,?_,?_,Frame.refl _⟩,?_,rfl,?_⟩
  · simpa [saved] using load_slot h
  · simp
  · simp [delta,bump]
  · exact ⟨_,StatusFlags.store_ofRFLAGS _ |>.symm⟩
  · intro p hp
    omega
  · intro j hj keep
    simp at keep
    obtain ⟨n0,n3,n4,n5,n14⟩ := keep
    simp [Ne.symm n0,Ne.symm n3,Ne.symm n4,Ne.symm n5,Ne.symm n14]
  · rfl

theorem call (hk : k < 67) (h : Clear s x k y) : GuardCert 3 y (Called s y k) := by
  have pc : y.pc = 0x2050e0 := h.pc.trans (by simp [dest,Nat.ne_of_lt hk])
  have bound := bounds s k hk
  apply GuardCert.atPc pc
  guard_step ip2050e0 with [h.stack,h.count,h.base,page_address]
  guard_step ip2050e4 with [h.stack,h.count,h.base,page_address]
  refine GuardCert.call ip2050eb 0x206f40 0x2050f0 (by decide +kernel) (by decide)
    (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [h.stack]
  · simp only [h.stack]
    decide
  apply GuardCert.done
  simp only [h.stack]
  refine ⟨⟨rfl,?_,?_,workspace s k hk,?_,?_,by decide,?_⟩,?_,?_,rfl⟩
  · simp
  · simp [table]
  · direct_bounds
  · simp [Separate]; omega
  · exact word64_at _ _ _
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · exact ⟨_,rfl⟩

theorem donePage (hk : k < 67) (h : Clear s x k y) (c : Called s y k z)
    (ret : Kernel.Proofs.Direct.ZeroPage.Post 0x123ff90 0x2050f0 (table s k) z t) :
    GuardCert 3 t (Clear s x (k+1)) := by
  have count : t.regs[14] = delta k := (ret.regs 14 (by decide) (by decide)).trans
    ((c.regs 14 (by decide) (by decide)).trans h.count)
  have base : t.regs[3] = c6iMetalLayout.slotPml4 s := (ret.regs 3 (by decide) (by decide)).trans
    ((c.regs 3 (by decide) (by decide)).trans h.base)
  have st : t.regs[4] = 0x123ffa0 := ret.sp
  apply GuardCert.atPc ret.pc
  guard_step ip2050f0 with [count,next_delta]
  guard_step ip2050f7 with [count,next_delta]
  refine GuardCert.jcc ip2050fe 0x2050e0 0x205100 (by decide +kernel) (by decide)
    (by decide) rfl ?_
  direct_normalize
  apply GuardCert.done
  refine ⟨?_,?_,?_,?_,?_,?_,h.cell_keep (t := t) hk c ret,h.carry (t := t) hk c ret⟩
  · exact delta_less hk
  · simp [base]
  · simp [st]
  · simp
  · intro j hj free
    simp at free
    obtain ⟨n0,n1,n7,n14⟩ := free
    simp [Ne.symm n14]
    by_cases nj : j = 4
    · subst j
      rw [st,← h.stack]
      exact h.keep _ hj (by decide)
    exact (ret.regs j hj (by simp [n0,n1,nj])).trans
      ((c.regs j hj (by simp [nj,n7])).trans
        (h.keep j hj (by simp [n0,n1,n7,n14])))
  · obtain ⟨_,he⟩ := h.flags
    obtain ⟨_,ce⟩ := c.flags
    rw [ret.flags,ce,he,Form.overwrite,Form.overwrite,Form.overwrite]
    exact ⟨_,rfl⟩

theorem pageOffMac (s : Fin 16) (k : Nat) (hk : k < 67) :
    OffMac (table s k) 4096 := by
  have range := bounds s k hk
  constructor <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega

end Kernel.Proofs.Direct.ColdGuard.SlotInit
