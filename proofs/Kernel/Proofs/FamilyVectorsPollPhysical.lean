import Kernel.Proofs.FamilyVectorsPollRetryRxCheck
import Kernel.Proofs.SysTransitionParkPhysical
import Kernel.Proofs.AssemblyPollPhase

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveBytes PassiveEffects PassiveAccess PhysicalTick
  VisitInvariant passivePlanKeep phaseEffects phaseSample)
open Kernel.Proofs.Direct.NetRun.DeferredTx (Retained)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k : Nat} {o : StepObs} {J : Addr → UInt8 → Prop}

theorem CodeCheck.physR (h : CodeCheck (fun _ => False) J w e sig
      (WithRx (TameKcR True WideKeep e sig)) k a c o) :
    CodeCheck (fun _ => False) J w e sig (WithRx (TameKc PhysKeep e sig)) k a c o :=
  ⟨⟨h.1.1,⟨fun p v mem hp => h.1.2.1.1.1 p v mem hp,h.1.2.1.1.2⟩,h.1.2.2⟩,h.2⟩

theorem CodeCheck.phys (h : CodeCheck (fun _ => False) J w e sig
      (WithRx (TameKc WideKeep e sig)) k a c o) :
    CodeCheck (fun _ => False) J w e sig (WithRx (TameKc PhysKeep e sig)) k a c o :=
  ⟨⟨h.1.1,⟨fun p v mem hp => h.1.2.1.1 p v mem hp,h.1.2.1.2⟩,h.1.2.2⟩,h.2⟩

theorem phaseArm_rx (s : NetRun.Ready.PhaseEdge w e sig k a c o)
    (rip : a.cpu.RIP = 0x2096b2 ∨ c.cpu.RIP = 0x2096b2) :
    a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
  rcases s with pause | ⟨_,t⟩
  · cases pause with
    | enter p =>
      rcases rip with r | r
      · rw [r]; decide
      · rw [p.trip.delivery.rip] at r
        exact absurd r (by decide)
    | leave p =>
      rw [p.trip.delivery.rip]
      decide
  · rw [t.ip]; decide

theorem pollEffects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hit : PollTickX w e sig b J k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) (access : PassiveAccess e sig b k) :
    PassiveEffects VisitInvariant w e sig b k := by
  have park := hit.1.1
  rcases hit.2 with c1 | c2 | ⟨s,_,_,rip⟩
  · exact physEffects hb edge c1.physR park nic access
  · exact physEffects hb edge c2.phys park nic access
  · have fr := (phaseSample s).frame hb.1
    refine phaseEffects hb edge s (phaseArm_rx s rip) ?_
    exact VisitInvariant.ordinary hb edge park.2.2.2.2.1 park.2.1 s.priv.2
      (fr.mono fun _ hp => .inl (.inr hp)) (fr.mono fun _ hp => .inr (.inl hp))
      (fr.mono fun _ hp => .inr (.inr (.inl hp)))

end Kernel.Proofs.Direct.SlotModel.SysTransition
