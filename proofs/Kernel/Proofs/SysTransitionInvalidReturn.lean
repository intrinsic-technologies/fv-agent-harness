import Kernel.Proofs.SysTransitionFaultJump

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule (stackTF OutsideTF)
open Kernel.Proofs.Direct.ProcessRun (lm)
open Kernel.Proofs.Direct.SlotModel.Schedule
  (Restored AtFrame modeAddr mode_nat userCS userSS OutsideRestore)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {i : Fin 16} {ret : Addr} {x y z v : View}

def failedChecks (i : Fin 16) (m : Ram) : Nat :=
  if procWord i m 18 = 0x2b then (if procWord i m 21 = 0x23 then 9 else 5) else 3

def badExitCost (i : Fin 16) (m : Ram) : Nat := 121 + (5 + failedChecks i m + 15)

theorem restoredChecks (h : Restored i ret x y) :
    rejectionCost y.ram = failedChecks i x.ram := by
  have cs : userCS y.ram = procWord i x.ram 18 := (h.words 18 (by decide)).read
  have ss : userSS y.ram = procWord i x.ram 21 := (h.words 21 (by decide)).read
  unfold rejectionCost failedChecks
  rw [cs,ss]

theorem restoredGuards (h : Restored i ret x y) : Frame GuardBytes x.ram y.ram := by
  rintro p (hp | hp)
  · apply h.frame
    unfold OutsideRestore OutsideTF Window stackTF
    rw [mode_nat]
    unfold Window at hp
    simp only [BitVec.reduceToNat]
    omega
  · exact h.roles p hp

structure AtBadExit (i : Fin 16) (ret : Addr) (x v : View) : Prop where
  called : ∃ y z, Restored i ret x y ∧ AtFrame y.ram 0x2071c8 z ∧ BadCall i z v

theorem AtBadExit.tables (h : AtBadExit i ret x v) : Frame BootPT.area x.ram v.ram := by
  obtain ⟨y,z,rest,bad,call⟩ := h.called
  have fr := call.frame
  rw [bad.ram] at fr
  exact rest.tables.trans (fr.mono (by unfold BootPT.area Window; intros; omega))

theorem AtBadExit.guards (h : AtBadExit i ret x v) : Frame GuardBytes x.ram v.ram := by
  obtain ⟨y,z,rest,bad,call⟩ := h.called
  have fr := call.frame
  rw [bad.ram] at fr
  apply (restoredGuards rest).trans
  apply fr.mono
  rintro p (hp | ⟨u,hp⟩) <;> unfold Window at * <;> omega

theorem restoreBad (restore : Cert 121 x (Restored i ret x))
    (jump : (ret = 0x2070b2 ∨ ret = 0x2071d0) ∨ ret = 0x20749b)
    (mode : memLoad x.ram (modeAddr i) 32 = 0)
    (cur : ramReadU32 x.ram lm.currentSlotAddr = i.val.toUInt32)
    (bad : ¬ CanResume i x.ram) :
    Cert (badExitCost i x.ram) x (AtBadExit i ret x) := by
  refine restore.bind (m := 5 + failedChecks i x.ram + 15) fun y h => ?_
  have now := (same_current (restoredGuards h)).trans cur
  have zero : y.regs[0] = 0 := by rw [h.mode,mode]; rfl
  rw [← restoredChecks h]
  rcases jump with normal | rfl
  · have path := bad_sysret h normal zero (fun good => bad ((restored_valid h).mp good)) now
    exact path.weaken fun _ ⟨z,frame,call⟩ => ⟨y,z,h,frame,call⟩
  · refine (fault_bad h zero bad).bind (m := 15) fun z frame => ?_
    exact (trap_bad_return frame now).weaken fun _ call => ⟨y,z,h,frame,call⟩

theorem FastSelection.invalid (a : FastSelection i ret x)
    (cur : ramReadU32 x.ram lm.currentSlotAddr = i.val.toUInt32)
    (bad : ¬ CanResume i x.ram) :
    Cert (badExitCost i x.ram) x (AtBadExit i ret x) :=
  restoreBad a.restore (.inl a.jump) a.mode cur bad

end Kernel.Proofs.Direct.SlotModel.SysTransition
