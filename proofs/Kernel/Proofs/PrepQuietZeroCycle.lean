import Kernel.Proofs.PrepQuietZeroEntry
import Kernel.Proofs.PrepQuietGuards

namespace Kernel.Proofs.Direct.PrepQuiet.Page
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open ZeroPage (Loop offset)
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 650000

variable {w : InitialWorld} {l : Loader} {a : Addr} {x y : View} {i : Nat}

theorem cycle (page : a = 0x803000) (bank : Bank y.ram)
    (hi : i < 512) (h : Loop a x i y) :
    PrepCert.Cert w l 4 y (Loop a x (i+1)) := by
  have pc : y.pc = 0x206f70 := h.pc.trans (by simp [ZeroPage.next,Nat.ne_of_lt hi])
  have base : a.toNat = 0x803000 := by rw [page]; rfl
  have addr : (offset a i).toNat = a.toNat + 8*i := addr_sum _ _ (by omega)
  have write : PrepCert.Store y.ram (offset a i) 8 := access bank (.inl (by omega))
  have permit : PrepCert.Permit w l (.store (offset a i) 0#64) := by
    intro p lo up
    exact .inl (.inl (show 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000 by omega))
  apply PrepCert.Cert.atPc pc
  prep_step ip206f70 with [h.arg,h.index,scaled]
  · exact write
  · exact permit
  prep_step ip206f78 with [h.index,bump_next]
  prep_step ip206f7b with [h.index,bump_next]
  prep_jcc ip206f82 to 0x206f70 else 0x206f84
  apply PrepCert.Cert.done
  obtain ⟨f,fl⟩ := h.flags
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact bump_branch (limit := 512) (i+1) hi (by decide) 0x206f70 0x206f84
  · simp [h.arg]
  · simp
  · intro j hj ne
    have hj' : 1 ≠ j := fun eq => ne (by simp [eq])
    simp [hj']
    exact h.regs j hj ne
  · rw [fl,Form.overwrite]
    exact ⟨_,rfl⟩
  · intro e
    rw [fl,Form.overwrite,e]
    rfl
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact WordAt.write _ _ _
    · have old : (offset a j).toNat = a.toNat + 8*j := addr_sum _ _ (by omega)
      exact (h.filled j lt).past (offset a i) 0 (by unfold Separate; omega)
  · exact Frame.afterWrite _ (offset a i) 0#64 h.outside (by omega)
      fun _ out lo up => out (by unfold Window; omega)

theorem clear (bank : Bank y.ram) (en : ZeroPage.Entered x 0x803000 y) :
    PrepCert.Cert w l (4*512) y (fun z => Loop 0x803000 y 512 z ∧ Bank z.ram) := by
  refine PrepCert.Cert.iterate (cost := 4) (limit := 512)
    (fun i z => Loop 0x803000 y i z ∧ Bank z.ram) ?_ 512 rfl ⟨en.start,bank⟩
  intro i z hi cur
  exact (cycle rfl cur.2 hi cur.1).present.weaken fun _ state =>
    ⟨state.1,fun p hp => state.2 p (cur.2 p hp)⟩

end Kernel.Proofs.Direct.PrepQuiet.Page
