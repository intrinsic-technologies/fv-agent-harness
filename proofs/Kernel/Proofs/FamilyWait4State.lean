import Kernel.Proofs.FamilyWait4Return
import Kernel.Proofs.FamilyWait4Free

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.FamilyWait4 (Stack pushRam freeRam Below FreeWin)
open Kernel.Proofs.Direct.SlotModel.Schedule (stateWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {a c : PlatformState} {x y z : View}
  {S : Addr} {i : Fin 16} {k : Nat}

theorem endInputs (hw : valid w) (sh : Direct.HighCert.Shadow w z y)
    (rel : Direct.HighCert.Matches (fun _ => False) y (view c)) :
    Frame Inputs z.ram c.cpu.external := fun p hp =>
  (rel.mem p (Direct.HighCert.Support.inputs _ hp)).trans
    (sh.mem p (Direct.outside_payload hw 3 p (.inr (.inr hp))))

theorem entryInputs (hw : valid w) : Frame Inputs (Direct.HighCert.mask w (view a)).ram a.cpu.external :=
  fun p hp => ((Direct.HighCert.Shadow.masked w (view a)).mem p
    (Direct.outside_payload hw 3 p (.inr (.inr hp))))

theorem waitStateInside (v : Fin 16) : Inside Inputs (Direct.ProcessRun.fieldAddr v 688) (32/8) :=
  (Direct.ProcessRun.field_workspace v (off := 688) (n := 4) (by decide)).mono fun _ hp => .inl hp

theorem state_keep (stack : Stack S) (v : Fin 16) :
    Inside (fun p => ¬ Below S p ∧ ¬ (c6iMetalLayout.slotRange i).contains p)
      (Direct.ProcessRun.fieldAddr v 688) (32/8) := by
  have e := Direct.ProcessRun.field_nat v (off := 688) (by decide)
  have := v.isLt
  refine ⟨by rw [e]; omega,by rw [e]; omega,fun p lo hi => ⟨?_,fun hit => ?_⟩⟩
  · unfold Below
    rw [e] at lo hi
    rcases stack with rfl | rfl | rfl <;> simp only [BitVec.reduceToNat] <;> omega
  · have := UserCopy.Bulk.slot_high hit
    rw [e] at hi
    omega

theorem state_other {k : Nat} (v : Fin 16) (ne : v.val ≠ k) (hk : k < 16) :
    Inside (fun p => ¬ FreeWin k p) (Direct.ProcessRun.fieldAddr v 688) (32/8) := by
  have e := Direct.ProcessRun.field_nat v (off := 688) (by decide)
  have := v.isLt
  refine ⟨by rw [e]; omega,by rw [e]; omega,fun p lo hi hw => ?_⟩
  unfold FreeWin at hw
  rw [Direct.FamilyWait4.slot_toNat hk] at hw
  rw [e] at lo hi
  omega

theorem free_state (hk : k < 16) (m : Ram) : Direct.FamilyWait4.stateAt (freeRam m k) k = 0 := by
  have e8 : (Direct.FamilyWait4.slot k + 8).toNat = 0x20d4c0 + 912 * k + 8 :=
    Direct.FamilyWait4.slot_off_toNat hk 8 (by omega)
  have e := Direct.FamilyWait4.slot_toNat hk
  unfold Direct.FamilyWait4.stateAt Direct.FamilyWait4.freeRam
  rw [read_past _ _ _ _ _ (by unfold Separate; rw [e8,e]; omega),slot_field hk]
  exact zeroState m ⟨k,hk⟩

theorem waitState (hw : valid w) (stack : Stack S)
    (done : WaitDone S (Direct.HighCert.mask w (view a)) i z) (sh : Direct.HighCert.Shadow w z y)
    (rel : Direct.HighCert.Matches (fun _ => False) y (view c)) (v : Fin 16) :
    stateWord c.cpu.external v = stateWord a.cpu.external v ∨
      (stateWord a.cpu.external v = 3 ∧ stateWord c.cpu.external v = 0) := by
  have ce : stateWord c.cpu.external v = memLoad z.ram (Direct.ProcessRun.fieldAddr v 688) 32 :=
    (endInputs hw sh rel).load (waitStateInside v)
  have ae : stateWord a.cpu.external v =
      memLoad (Direct.HighCert.mask w (view a)).ram (Direct.ProcessRun.fieldAddr v 688) 32 :=
    (entryInputs hw).load (waitStateInside v)
  rcases done with ⟨_,r⟩ | ⟨k,m,hk,z3,r,fm,_⟩ | ⟨m,r,fm⟩
  · left
    rw [ce,ae,r.ram]
    exact (Direct.FamilyWait4.push_frame stack _).load ((state_keep (i := i) stack v).mono fun _ h => h.1)
  · by_cases same : v.val = k
    · right
      have hv : v = ⟨k,hk⟩ := Fin.ext same
      subst hv
      rw [ce,ae,r.ram,← slot_field hk]
      exact ⟨z3,free_state hk m⟩
    · left
      rw [ce,ae,r.ram]
      exact ((Direct.FamilyWait4.free_frame hk m).load (state_other v same hk)).trans
        (fm.load (state_keep stack v))
  · left
    rw [ce,ae,r.ram]
    exact fm.load ((state_keep (i := i) stack v).mono fun _ h => h.1)

end Kernel.Proofs.Direct.SlotModel.SysTransition
