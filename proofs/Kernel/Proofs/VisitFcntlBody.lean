import Kernel.Proofs.VisitFcntlLeaf
import Kernel.Proofs.VisitFcntlAnswer
import Kernel.Proofs.SysCallFcntlOutside

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet.VisitBody
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (RuntimeTables Records Channels Owners)
open Kernel.Proofs.Direct.ProcessRun (RoleStep Roles)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall PidStep Fresh AtDispatchEntry
  AnswerWords GuardBytes ScheduledAnswer)
open Kernel.Proofs.Direct.Assembly.Slice (LaterUser UserResources PeerState)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen OrdinaryCall)
open Kernel.Proofs.Direct.NetRun.DenialVisit.FcntlRow (Answered)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}

theorem advanceHist {s : TraceStates} {t : Nat} {o : StepObs} {owner : Owners}
    (h : SysTransition.History.Step w e sig t (s t) (s (t+1)) o)
    (seen : ∃ j ≤ t, (s j).cpu.CPL = 3) (roles : Roles s t) (channels : Channels s t owner) :
    Roles s (t+1) ∧ Channels s (t+1) owner := by
  have roleFr : Frame ProcessRun.RoleBytes (s t).cpu.external (s (t+1)).cpu.external :=
    h.request.guards.mono fun _ hp => .inr hp
  have fr : Kernel.Proofs.Registry.ChannelFrame s t := .of_frames h.files roleFr
  exact ⟨roles.advance (RoleStep.frame roleFr) (fun _ eq => (h.skip eq).elim),
    channels.frame_after seen (fun _ => h.skip) fr.same fr.live (fun v _ => fr.original v)⟩

theorem channelsHist {b a c : PlatformState} {k l : Nat} {owner : Owners}
    (path : Span e sig (SysTransition.History.Step w e sig) k a l c)
    (state : traceWith e sig b k = a) (cov : CoveredPrefix e sig b k)
    (seen : ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3)
    (roles : Roles (traceWith e sig b) k) (channels : Channels (traceWith e sig b) k owner) :
    Roles (traceWith e sig b) l ∧ Channels (traceWith e sig b) l owner := by
  have steps := (path.traced state cov).2.2
  have le := path.fold (fun j _ => k ≤ j) (Nat.le_refl _) fun _ _ _ _ h _ _ => Nat.le.step h
  clear path
  induction le with
  | refl => exact ⟨roles,channels⟩
  | @step j hj ih =>
    obtain ⟨r,ch⟩ := ih (fun t lo hi => steps t lo (by omega))
    obtain ⟨v,lt,user⟩ := seen
    exact advanceHist (steps j hj (Nat.lt_succ_self _)) ⟨v,Nat.le_trans lt hj,user⟩ r ch

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Quiet.VisitBody
