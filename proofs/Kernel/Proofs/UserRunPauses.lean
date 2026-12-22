import Kernel.Proofs.UserRunCode
import Kernel.Proofs.UserRunFirst
import Kernel.Proofs.RunNmiSequence
import Kernel.Proofs.RunServiceManaged
import Kernel.Proofs.UserRunRestart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable
open SlotModel.FaultDispatch (Owner)
open ProcessRun (Roles)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j h : Nat} {b c d z : PlatformState} {i : Fin 16} {o r : StepObs}

theorem UserEdge.enter (trip : RunNmi.UserRoundTrip i w e sig k c d z o r)
    (p : Resume.Boundary (RunPrefix I) w e sig b k c) (src : AtUser w sig k i c)
    (device : RunService.UserBoundary w e sig b k c) : UserEdge w e sig b i k c d o := by
  have eq := PlatformStepResult.next.inj (trip.trip.enter.symm.trans trip.retired.step.retire)
  have tr : Transition w e sig b k c i d o :=
    ⟨⟨trip.trip.enter,trip.runEnter,trip.handlerControl,.inr ⟨_,_,trip⟩⟩,
      ⟨_,trip.retired,Prod.ext eq.1 eq.2⟩,fun _ => trip.prepared.accept.event,.inr ⟨_,_,trip⟩⟩
  exact tr.userEdge p (trip.checked b src.ready.toSource) device

theorem AtUser.afterPauses (src : AtUser w sig k i c) (hb : Booted pin w e b)
    (path : Span e sig (RunEdge w e sig) 0 b k c)
    (dev : RunService.Managed e sig b h k c)
    (owner : Owner i c) (roles : Roles (traceWith e sig b) k)
    (balanced : FsRun.Balanced c.cpu.external) (pauses : RunNmi.UserPauses i w e sig k c j d) :
    Span e sig (UserEdge w e sig b i) k c j d ∧
      AtUser w sig j i d ∧ RunService.Managed e sig b h j d ∧ Owner i d ∧
      Roles (traceWith e sig b) j ∧ FsRun.Balanced d.cpu.external ∧
      ∀ va u, userMappedByte d.cpu.external va u i ↔ userMappedByte c.cpu.external va u i := by
  induction pauses with
  | nil => exact ⟨.zero _ _,src,dev,owner,roles,balanced,fun _ _ => Iff.rfl⟩
  | cons trip _ ih =>
    have now := src.sinceBoot hb path
    obtain ⟨own,later,files⟩ := resumedRegistry trip (at_prefix now) src owner roles balanced
    have through := path.trans trip.detour.span
    obtain ⟨tail,endUser,endDev,endOwner,endRoles,endFiles,code⟩ :=
      ih (trip.atUser src) through (dev.roundTrip hb now.covered trip) own later files
    have pair := trip.trip.detour (P := UserEdge w e sig b i)
      (.enter trip now src (.between dev.toMarked.toBetween)) (.leave trip)
    exact ⟨pair.span.trans tail,endUser,endDev,endOwner,endRoles,endFiles,
      fun va u => (code va u).trans (src.resumeMapped trip va u)⟩

end Kernel.Proofs.Direct.UserRun
