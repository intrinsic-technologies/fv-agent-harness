import Kernel.Proofs.RegistryNmi
import Kernel.Proofs.RegistryService
import Kernel.Proofs.RegistryNic
import Kernel.Proofs.SysTransitionDelivery
import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.RegistryPCJournalPlan
import Kernel.Proofs.FsRunEdges
import Kernel.Proofs.TrapLandingPriority
import Kernel.Proofs.UserRunIssued

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Direct Direct.RunSecurity Direct.SlotModel.TrapLanding.Debug
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure ChannelState (s : TraceStates) (k : Nat) (owner : FsRun.Owners) : Prop where
  seen : ∃ u ≤ k, (s u).cpu.CPL = 3
  roles : ProcessRun.Roles s k
  channels : FsRun.Channels s k owner

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d z : PlatformState} {k j n : Nat} {o r : StepObs} {i : Fin 16}
  {s : TraceStates} {I : Invariant} {owner : FsRun.Owners} {ip : Addr}
  {t : BusCpu} {P : Check}

theorem ChannelState.advance (h : ChannelState s k owner)
    (role : Frame roleBytes (s k).cpu.external (s (k+1)).cpu.external)
    (files : Frame fileBytes (s k).cpu.external (s (k+1)).cpu.external)
    (skip : (s k).cpu.CPL = 0 → PC.skip (s k)) : ChannelState s (k+1) owner := by
  obtain ⟨u,le,user⟩ := h.seen
  have pass : ChannelFrame s k := .of_frames files role
  exact ⟨⟨u,Nat.le.step le,user⟩,
    h.roles.advance (.frame role) (fun ker ip => (skip ker ip).elim),
    pass.after h.seen skip h.channels⟩

theorem ChannelState.inputs (h : ChannelState s k owner)
    (f : Frame Inputs (s k).cpu.external (s (k+1)).cpu.external)
    (skip : (s k).cpu.CPL = 0 → PC.skip (s k)) : ChannelState s (k+1) owner :=
  h.advance (f.mono fun _ hp => loading_input (.inl hp))
    (f.mono fun _ hp => loading_input (.inr (.inl hp))) skip

theorem ChannelState.framed (h : ChannelState (traceWith e sig b) k owner)
    (state : traceWith e sig b k = c) (covered : CoveredPrefix e sig b k)
    (path : Span e sig (PC.protect P) k c j z)
    (frame : ∀ {l a d obs}, P l a d obs → Frame roleBytes a.cpu.external d.cpu.external ∧
      Frame fileBytes a.cpu.external d.cpu.external) :
    ChannelState (traceWith e sig b) j owner := by
  have history := path.fold (fun l v =>
    CoveredPrefix e sig b l ∧ traceWith e sig b l = v ∧ ChannelState (traceWith e sig b) l owner)
    ⟨covered,state,h⟩ (by
      rintro l a d obs ⟨cov,same,old⟩ edge hit
      obtain ⟨next,atD,_⟩ := edge.actual same cov
      refine ⟨next,atD,old.advance ?_ ?_ ?_⟩
      · rw [same,atD]
        exact (frame hit.1).1
      · rw [same,atD]
        exact (frame hit.1).2
      · rw [same]
        exact fun _ => hit.2)
  exact history.2.2

variable [Kernel.Proofs.NetworkConfig]

theorem ChannelState.journal (h : ChannelState (traceWith e sig b) k owner)
    (state : traceWith e sig b k = c) (covered : CoveredPrefix e sig b k)
    (path : Span e sig (PC.Journal.Step w e sig) k c j z) :
    ChannelState (traceWith e sig b) j owner :=
  h.framed state covered path fun hit => ⟨hit.roles,hit.files⟩

theorem ChannelState.call (h : ChannelState (traceWith e sig b) k owner)
    (req : SlotModel.SysTransition.IssuedCall w e sig b k i n ip) :
    ChannelState (traceWith e sig b) (k+1) owner := by
  apply h.inputs req.call.frame
  rw [req.call.entered.1]
  intro zero
  contradiction

end Kernel.Proofs.Registry
