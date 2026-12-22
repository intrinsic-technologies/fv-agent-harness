import Kernel.Proofs.PrepJoinFixed
import Kernel.Proofs.PrepNmiEffects

namespace Kernel.Proofs.Direct.PrepJoin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.Layout Kernel.Spec.GrubBoot PrepNmi

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def afterReturn (z : X86.State Unit) : X86.State Unit :=
  {z with
    SS := DescriptorRead.kss
    Event_Blocked := {z.Event_Blocked with NMI_BLOCKED := false}
    «Monitor::Is_Armed» := false
    «Monitor::Address» := 0
    «Monitor::Is_User_Monitor» := false
    Repeat_String_Operation := false
    Repeat_String_RF_Pending := false
    «MSRLIST::In_Process» := false
    Execution_Debug_Cause := .Debug_No_Exception
    «FRED::Event_Delivery_In_Progress» := false
    Concurrent_Exception := {z.Concurrent_Exception with valid := false}
    Default_Error_Code := 0
    Committed_To_Task_Switch := false
    Saving_Task_State_During_Task_Switch := false
    CET_Tracker_Updated := false}

def VectorBound (s : X86.State Ram) : Prop :=
  0 ≤ s.Interrupt_Vector ∧ s.Interrupt_Vector < 256

variable {s u : GrubBoot.State} {early : Bool} {z : X86.State Unit}

theorem VectorBound.raise {cpu : X86.State Ram} (h : VectorBound cpu)
    (a : Option AsyncSignal) : VectorBound (raiseCpuSignal a cpu) := by
  rcases a with _ | (_ | v)
  · exact h
  · exact h
  · change (0 : Int) ≤ (v.val : Int) ∧ (v.val : Int) < 256
    omega

theorem raised_state {cpu : X86.State Ram} (h : stablePart cpu = z)
    (a : Option AsyncSignal) : stablePart (raiseCpuSignal a cpu) = z := by
  rcases a with _ | (_ | _) <;> exact h

variable {x y : X86.State Ram} {len : Nat} {use : Use} {f : Addr → Bool}

theorem record_state (h : stablePart x = z)
    (book : residue y = Direct.record len use f {x with external := ()})
    (canonical : beforeFetch z = z) : stablePart y = z := by
  have step : stablePart y = beforeFetch (stablePart x) := by
    change stablePart (residue y) = _
    rw [book]
    cases use <;> rfl
  rw [step,h,canonical]

theorem record_vector (h : VectorBound x)
    (book : residue y = Direct.record len use f {x with external := ()}) : VectorBound y := by
  have keep : y.Interrupt_Vector = x.Interrupt_Vector := by
    change (residue y).Interrupt_Vector = _
    rw [book]
    cases use <;> rfl
  unfold VectorBound
  rw [keep]
  exact h

theorem resumed_vector (out : ∃ a b, u.cpu = (resume s (pause early a s) b).cpu)
    (h : VectorBound s.cpu) : VectorBound u.cpu := by
  obtain ⟨a,b,eq⟩ := out
  rw [eq]
  have pauseBound : VectorBound (pause early a s).cpu := h.raise a
  exact pauseBound.raise b

theorem resumed_state (out : ∃ a b, u.cpu = (resume s (pause early a s) b).cpu) :
    stablePart u.cpu = afterReturn (stablePart s.cpu) := by
  obtain ⟨a,b,eq⟩ := out
  rw [eq]
  rcases b with _ | (_ | _) <;> rcases a with _ | (_ | _) <;> rfl

theorem restored_state (r : Restored early s u) (h : stablePart s.cpu = z)
    (canonical : afterReturn z = z) : stablePart u.cpu = z := by
  rw [resumed_state r.exactCpu,h,canonical]

theorem restored_rep_state (r : RestoredRep early s u) (h : stablePart (Normal s.cpu) = z)
    (canonical : afterReturn z = z) : stablePart (Normal u.cpu) = z := by
  have eq : stablePart (Normal u.cpu) = afterReturn (stablePart (Normal s.cpu)) := by
    obtain ⟨a,b,out⟩ := r.exactCpu
    rw [out]
    rcases b with _ | (_ | _) <;> rcases a with _ | (_ | _) <;> rfl
  rw [eq,h,canonical]

end Kernel.Proofs.Direct.PrepJoin
