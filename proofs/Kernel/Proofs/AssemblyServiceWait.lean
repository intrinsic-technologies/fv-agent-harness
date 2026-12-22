import Kernel.Proofs.SysTransitionBlocked
import Kernel.Proofs.AssemblyPidInitial

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly.Slice (installedAtFirst)
open ProcessRun (field lm)
open SlotModel.SysTransition (RetryWords SavedFrame savedFrameInside procWord)
open RunGuardCold (adminPath)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {s : TraceStates} {j k l : Nat}

def ServiceWait (s : TraceStates) (k : Nat) : Prop :=
  field (s k) 0 lm.procStateOff = 2 →
    (procWord 0 (s k).cpu.external 14).toNat ∈ [0,1,2,3,30] →
    ∃ j, SlotModel.SysTransition.Waiting s j k

theorem ServiceWait.first (hb : Booted pin w e b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k) : ServiceWait (traceWith e sig b) k := by
  obtain ⟨⟨_,_,_,install⟩,_⟩ := installedAtFirst hb (adminPath hb sig) first
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,launch,_⟩ := install
  obtain ⟨_,_,_,_,_,scheduled,_,entry⟩ := launch.via
  have roles := scheduled.service.files.roles.frame
    (entry.frame.mono fun _ hp => PidRun.launchBytes (.inr hp))
  intro blocked
  have bad : (1 : UInt32) = 2 := (roles.table.role 0 (by decide)).1.symm.trans blocked
  contradiction

theorem ServiceWait.entered (enter : Transport.entered pin s j 0)
    (service : Transport.service lm s j) (lt : j < k)
    (away : ∀ t, j < t → t ≤ k → (s t).cpu.CPL = 3 → ¬ Transport.active (s t) 0)
    (words : RetryWords 0 (s j) (s k).cpu.external) : ServiceWait s k := by
  intro state allowed
  rw [words.ax] at allowed
  exact ⟨j,lt,enter,service,allowed,away,state,words⟩

theorem ServiceWait.carry (h : ServiceWait s k) (le : k ≤ l)
    (away : ∀ t, k < t → t ≤ l → (s t).cpu.CPL = 3 → ¬ Transport.active (s t) 0)
    (prior : field (s l) 0 lm.procStateOff = 2 →
      field (s k) 0 lm.procStateOff = 2 ∧ Frame (SavedFrame 0) (s k).cpu.external (s l).cpu.external) :
    ServiceWait s l := by
  intro blocked allowed
  obtain ⟨old,fr⟩ := prior blocked
  have eq : procWord 0 (s l).cpu.external 14 = procWord 0 (s k).cpu.external 14 :=
    fr.load ((savedFrameInside 0).sub (8*14) 8 (by decide))
  rw [eq] at allowed
  obtain ⟨j,wait⟩ := h old allowed
  exact ⟨j,wait.later le away blocked fr⟩

theorem ServiceWait.wake (awake : field (s k) 0 lm.procStateOff ≠ 2) : ServiceWait s k :=
  fun blocked => (awake blocked).elim

theorem ServiceWait.handler (h : ServiceWait s k)
    (state : field (s k) 0 lm.procStateOff = 2)
    {nr : Addr} (number : procWord 0 (s k).cpu.external 14 = nr)
    (allowed : nr.toNat ∈ [0,1,2,3,30]) :
    ∃ j, SlotModel.SysTransition.Waiting s j k :=
  h state (by rw [number]; exact allowed)

end Kernel.Proofs.Direct.NetRun.DenialVisit
