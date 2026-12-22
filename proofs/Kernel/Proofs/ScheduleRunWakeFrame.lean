import Kernel.Proofs.ScheduleRunRetryStack

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition (RetryStack raxCell rax_nat rax_inside)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {m t : Ram} {v : Fin 16} {result p : Addr}

def wakeRam (m : Ram) (v : Fin 16) (result : Addr) :=
  memStore (memStore m (raxCell v) result) (fieldAddr v 688) 1#32

def WakeOutside (v : Fin 16) (p : Addr) :=
  Inputs p ∧ ¬ Window (raxCell v).toNat 8 p ∧ ¬ Window (fieldAddr v 688).toNat 4 p

theorem wake_before (v : Fin 16) (m : Ram) (result : Addr) :
    stateWord (memStore m (raxCell v) result) v = stateWord m v := by
  refine read_past _ _ _ _ _ ?_
  have := rax_nat v
  have := field_nat v (off := 688) (by decide)
  unfold Separate
  omega

theorem wake_outside (fr : Frame Inputs (wakeRam m v result) t) :
    Frame (WakeOutside v) m t := by
  have ra := rax_nat v
  have st := field_nat v (off := 688) (by decide)
  refine Frame.trans ?_ (fr.mono fun _ hp => hp.1)
  unfold wakeRam
  refine Frame.afterWrite _ _ _ ?_ (by omega) ?_
  · refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
    exact fun _ hp lo hi => hp.2.1 ⟨lo,hi⟩
  exact fun _ hp lo hi => hp.2.2 ⟨lo,hi⟩

theorem WakeOutside.stack (v : Fin 16) (idle : Bool) (h : RetryStack (retrySp idle) p) :
    WakeOutside v p := by
  have low := h.1
  have ra := rax_nat v
  have st := field_nat v (off := 688) (by decide)
  refine ⟨RetryStack.input (retrySp.choice idle) h,?_⟩
  unfold Window
  cases idle <;> simp [retrySp] at low <;> omega

theorem WakeOutside.held {u : Fin 16} (ne : u ≠ v) (h : HeldBytes u p) :
    WakeOutside v p := by
  have ra := rax_nat v
  have st := field_nat v (off := 688) (by decide)
  refine ⟨h.input,?_⟩
  unfold HeldBytes BootPT.area Window at h
  rw [procTF_nat] at h
  unfold Window
  omega

end Kernel.Proofs.Direct.SlotModel.Schedule
