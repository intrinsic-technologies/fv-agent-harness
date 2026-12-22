import Kernel.Proofs.FsRunPidInterval
import Kernel.Proofs.RegistryPCChannels
import Kernel.Proofs.FsRunPidPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FsRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d z : PlatformState} {j k : Nat} {i : Fin 16} {o r : StepObs}
  {ip sp : Addr} {owner : Owners}

open Kernel.Proofs.Direct.SlotModel.SysTransition (PidVisit)
open Kernel.Proofs.Direct.SlotModel.Schedule (VisitStep FreshStep)
open Kernel.Proofs.Direct.Schedule (ChangeDetail Recorded)
open Kernel.Proofs.KernelObjects.FdPipe
variable {a h : PlatformState} {l n t : Nat}

theorem change_present (step : ChangeDetail w e sig i k c d o) :
    Present d.cpu.external := by
  rcases step with (normal | ⟨_,_,_,_,save⟩) | start
  · exact history_present normal
  · exact save.ready.present
  · exact start.launch.elim history_present (fun ctrl => ctrl.support.present)

theorem visit_present (step : VisitStep w e sig i k c d o) :
    Present d.cpu.external := by
  rcases step with change | normal | (pause | ⟨ctrl,_⟩)
  · exact change_present change
  · exact history_present normal
  · exact history_present (w := w) (e := e) (sig := sig) (k := k) (a := c) (c := d) (o := o) (.inl pause)
  · exact ctrl.support.present

theorem visit_channels (p : PidVisit w e sig b j n i ip l c)
    (ch : Channels (traceWith e sig b) j owner)
    (path : Span e sig (Registry.PC.protect (Recorded e sig (VisitStep w e sig i))) l c t z) :
    ChannelPath (traceWith e sig b) l t ∧ ProcessRun.Roles (traceWith e sig b) t ∧
    Channels (traceWith e sig b) t owner := by
  obtain ⟨before,covered,atL⟩ := p.index
  obtain ⟨roles,channels⟩ := p.registry ch
  have pre : Registry.ChannelState (traceWith e sig b) l owner :=
    ⟨⟨j,by omega,p.issued.call.entered.1⟩,roles,channels⟩
  have post := pre.framed atL covered path (fun step => ⟨step.2.roles,step.2.files⟩)
  refine ⟨?_,post.roles,post.channels⟩
  intro u lo hi
  have h := (path.traced atL covered).2.2 u lo hi
  exact .of_frame h.2 h.1.2.files

theorem visit_prefix (p : PidVisit w e sig b j n i ip l c)
    (u : Assembly.User w e sig b j (traceWith e sig b j) i)
    (path : Span e sig (Registry.PC.protect (Recorded e sig (VisitStep w e sig i))) l c t z) :
    CoveredPrefix e sig b t ∧ traceWith e sig b t = z ∧
    ChannelPath (traceWith e sig b) l t ∧ ProcessRun.Roles (traceWith e sig b) t ∧
    (∃ owners, Channels (traceWith e sig b) t owners) ∧
    Transport.pipeChannelTopology lm (traceWith e sig b) t ∧
    FdTables z.cpu.external ∧ Balanced z.cpu.external ∧ Ends z.cpu.external ∧
    SameChannels (traceWith e sig b j).cpu.external z.cpu.external := by
  obtain ⟨owners,ch⟩ := u.system.channels
  obtain ⟨hist,roles,channels⟩ := visit_channels p ch path
  obtain ⟨_,covered,atL⟩ := p.index
  obtain ⟨cov,atT,_⟩ := path.traced atL covered
  obtain ⟨_,_,_,dispatch⟩ := p.route
  have caller : Frame Registry.fileBytes (traceWith e sig b j).cpu.external c.cpu.external :=
    dispatch.path.fold (fun _ x => Frame Registry.fileBytes (traceWith e sig b j).cpu.external x.cpu.external)
      (dispatch.entry.frame.mono fun _ hp => (records_of_files hp).input)
      (fun _ _ _ _ prev _ step => prev.trans step.files)
  have fr : Frame Registry.fileBytes (traceWith e sig b j).cpu.external z.cpu.external :=
    path.fold (fun _ x => Frame Registry.fileBytes (traceWith e sig b j).cpu.external x.cpu.external)
      caller
      (fun _ _ _ _ prev _ step => prev.trans step.1.2.files)
  have pr := path.fold (fun _ x => Present x.cpu.external) p.conditions.present
    (fun _ _ _ _ _ _ step => visit_present step.1.1)
  exact ⟨cov,atT,hist,roles,⟨owners,channels⟩,channels.topology,
    file_fields u.system.files u.system.balanced u.system.ends fr pr⟩

end Kernel.Proofs.Direct.FsRun
