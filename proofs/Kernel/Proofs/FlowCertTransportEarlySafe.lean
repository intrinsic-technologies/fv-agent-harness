import Kernel.Proofs.FlowCertTransportEarlyColdPlan
import Kernel.Proofs.SysTransitionCopyOutEntry

namespace Kernel.Proofs.Direct.NetRun.Early
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (RxSafe)
open Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxHeartbeats 300000

structure SafeKept (P : Check) (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  logged : PC.protect P k a c o
  safe : RxSafe a
  budget : Frame BudgetBytes a.cpu.external c.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j : Nat} {o r : StepObs} {P Q : Check}

theorem Kept.toSafe (h : Kept P i a c o) : SafeKept P i a c o :=
  ⟨h.logged,.inl h.other,h.budget⟩

theorem SafeKept.relabel (h : SafeKept P i a c o) (q : Q i a c o) : SafeKept Q i a c o :=
  ⟨⟨q,h.logged.2⟩,h.safe,h.budget⟩

theorem SafeKept.history (path : Span e sig (SafeKept P) i a j c) (state : traceWith e sig b i = a)
    (covered : CoveredPrefix e sig b i) : ∀ t, i ≤ t → t < j →
      RxSafe (traceWith e sig b t) ∧
      Frame BudgetBytes (traceWith e sig b t).cpu.external
        (traceWith e sig b (t+1)).cpu.external := by
  intro t lo hi
  have h := (path.traced state covered).2.2 t lo hi
  exact ⟨h.safe,h.budget⟩

variable [Kernel.Proofs.NetworkConfig]

theorem SafeKept.detour (pre : Live.Ready w e a) (trip : Nmi.LiveRoundTrip w e sig i a d c o r)
    (no : PC.skip a) (safe : RxSafe a) (en : P i a d o) (lv : P (i+1) d c r) :
    Resume.Detour e sig (SafeKept P) i a (i+2) c := by
  obtain ⟨left,right⟩ := liveFrames pre.cpu.world pre.precise trip
  have mid : OutsideEntry d.cpu.RIP := by
    rw [trip.trip.delivery.rip]
    unfold OutsideEntry
    decide
  exact trip.trip.detour ⟨⟨en,no⟩,safe,left⟩ ⟨⟨lv,mid.1⟩,.inl mid.2,right⟩

end Kernel.Proofs.Direct.NetRun.Early
