import Kernel.Proofs.SlotClear

namespace Kernel.Proofs.Direct.SlotInit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open SlotMap
variable {s : Fin 16} {x y z t : View} {k : Nat}

theorem donePage (hk : k < 67) (h : Clear s x k y) (c : Called s y k z)
    (ret : ZeroPage.Post 0x123ff90 0x2050f0 (table s k) z t) :
    Cert 3 t (Clear s x (k+1)) := by
  have count : t.regs[14] = delta k := (ret.regs 14 (by decide) (by decide)).trans
    ((c.regs 14 (by decide) (by decide)).trans h.count)
  have base : t.regs[3] = c6iMetalLayout.slotPml4 s := (ret.regs 3 (by decide) (by decide)).trans
    ((c.regs 3 (by decide) (by decide)).trans h.base)
  have st : t.regs[4] = 0x123ffa0 := ret.sp
  apply Cert.atPc ret.pc
  slot_cycle [count,next_delta]
  apply Cert.done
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

theorem step (hk : k < 67) (h : Clear s x k y) :
    Cert 2066 y (Clear s x (k+1)) :=
  (call hk h).bind (m := 2063) fun _ c =>
    (ZeroPage.run c.inputs).bind (m := 3) fun _ ret => donePage hk h c ret

theorem allPages (h : Clear s x 0 y) : Cert (2066*67) y (Clear s x 67) :=
  Cert.iterate (Clear s x) (fun lt => step lt) 67 rfl h

end Kernel.Proofs.Direct.SlotInit
