import Kernel.Proofs.SysTransitionPidFirst
import Kernel.Proofs.RunServiceRegistration
import Kernel.Proofs.RunServiceDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
open Kernel.Proofs.Direct.ProcessRun (Roles)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k l n t : Nat} {b c d : PlatformState} {i : Fin 16} {ip : Addr} {o : StepObs}

def PidStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun u x y obs => Visits.Controlled (Logged.Checked w e sig) u x y obs ∨
    History.Step w e sig u x y obs

namespace PidStep
variable (s : PidStep w e sig k c d o)
include s

theorem dispatch : DispatchStep w e sig k c d o :=
  Or.elim s (fun p => .inl p.1.1.1) fun p => .inr p.request.kernel

theorem tick (b : PlatformState) : Assembly.Tick w e sig b k c d o :=
  s.dispatch.tick (Or.elim s (fun p => p.2.1) fun p => p.control)

theorem beforeStore : RunMac.BeforeStore e (raiseSignal (sig k) c) :=
  Or.elim s (fun p => p.1.1.2) fun p => p.request.beforeStore

theorem skip : Registry.PC.skip c :=
  Or.elim s (fun p => p.1.2) fun p => p.skip

theorem files : Frame Registry.fileBytes c.cpu.external d.cpu.external :=
  Or.elim s (fun p => p.1.1.1.files) fun p => p.files

theorem roleFrame : Frame Registry.roleBytes c.cpu.external d.cpu.external :=
  Or.elim s (fun p => p.1.1.1.roleFrame) fun p => p.request.guards.mono fun _ hp => .inr hp

end PidStep

theorem PidVisit.history (p : PidVisit w e sig b j n i ip l d) :
    Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d := by
  obtain ⟨_,_,path,out⟩ := p.route
  exact (path.map (Q := PidStep w e sig) (fun _ _ _ _ _ s => Or.inl s)).trans
    (out.path.map fun _ _ _ _ _ s => Or.inr s)

theorem IssuedCall.pidRegistry {owners : FsRun.Owners} (h : IssuedCall w e sig b j i n ip)
    (path : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k c)
    (old : FsRun.Channels (traceWith e sig b) j owners) :
    Roles (traceWith e sig b) k ∧ FsRun.Channels (traceWith e sig b) k owners := by
  have init := h.registry (.zero _ _) old
  have steps := (path.traced (b₀ := b) rfl h.covered).2.2
  have le := path.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _)
    fun _ _ _ _ prev _ _ => Nat.le.step prev
  clear path
  induction le with
  | refl => exact init
  | @step u lo ih =>
    obtain ⟨roles,ch⟩ := ih (fun z a b => steps z a (by omega))
    have s := steps u lo (Nat.lt_succ_self _)
    have fr : Registry.ChannelFrame (traceWith e sig b) u := .of_frames s.files s.roleFrame
    exact ⟨roles.advance (.frame s.roleFrame) (fun _ eq => (s.skip eq).elim),
      ch.frame_after ⟨j,Nat.le_of_lt lo,h.call.entered.1⟩ (fun _ => s.skip) fr.same fr.live
        (fun slot _ => fr.original slot)⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
