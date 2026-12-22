import Harness.Proofs.ProcessSlotServiceLaunch
import Harness.Proofs.ProcessToolsLaunchFirst
import Kernel.Proofs.ProcessFirstContinuity
import Kernel.Proofs.ProcessPipeCallFresh
import Kernel.Proofs.ProcessPipeCallSleepUser
import Kernel.Proofs.ProcessPipeUnselectedAtIssue
import Kernel.Proofs.ProcessPipeVectorFreshProof
import Kernel.Proofs.ProcessPipeVectorPlans
import Kernel.Proofs.ProcessSwitchImageVmProof
import Kernel.Proofs.ProcessSwitchImagePathCalls
import Kernel.Proofs.ProcessSwitchImageFdCalls
import Kernel.Proofs.ProcessSwitchImageWaitHandlers
import Kernel.Proofs.ProcessSwitchImageNetCases
import Kernel.Proofs.ProcessSwitchAnswerReturns
import Kernel.Proofs.ProcessForkFirst
import Kernel.Proofs.ProcessLaunchAssemble

namespace Harness.Proofs.Headline
open JobChannel.HTTPS.Agent Kernel.Proofs.Direct
open Kernel.Proofs.Direct.ProcessSwitch
set_option autoImplicit false

theorem closeLaunch
    (scalar : ImageCalls (fun n => n < 2)) (vector : ProcessPipeVector.VectorImages)
    (paths : PathImages) (files : FdImages) (vm : VmImages) (waits : WaitImages)
    (net : NetCalls) :
    ProcessLaunch.FreshVisits ∧ ProcessLaunch.CoreLaunch ∧ ProcessTools.ToolsLaunch ∧
      ServiceElf.Slot.ProcessLaunch.ServiceStartup ∧ ProcessFiles.FirstForkChild := by
  obtain ⟨visits, core, choice⟩ := firstContinuity scalar vector paths files vm waits net
  exact ⟨visits, core, ProcessTools.toolsLaunch visits,
    ServiceElf.Slot.ProcessLaunch.serviceStartup, ProcessFiles.firstForkChild choice⟩

theorem closeLaunchFromCalls
    (scalar : ImageCalls (fun n => n < 2)) (vector : ProcessPipeVector.VectorImages)
    (vm : VmImages) :
    ImageCuts ∧ (∀ {w e sig b}, AnswerReturns w e sig b) ∧
      ProcessLaunch.FreshVisits ∧ ProcessLaunch.CoreLaunch ∧ ProcessTools.ToolsLaunch ∧
      ServiceElf.Slot.ProcessLaunch.ServiceStartup ∧ ProcessFiles.FirstForkChild := by
  have cuts : ImageCuts := imageCuts scalar vector pathImages fdImages vm waitImages netCalls
  refine ⟨cuts, ?_, closeLaunch scalar vector pathImages fdImages vm waitImages netCalls⟩
  intro w e sig b
  exact ImageCuts.answerReturns cuts

theorem closeLaunchAtBoot :
    ImageCuts ∧ (∀ {w e sig b}, AnswerReturns w e sig b) ∧
      ProcessLaunch.FreshVisits ∧ ProcessLaunch.CoreLaunch ∧ ProcessTools.ToolsLaunch ∧
      ServiceElf.Slot.ProcessLaunch.ServiceStartup ∧ ProcessFiles.FirstForkChild :=
  closeLaunchFromCalls
    (ProcessPipeCall.scalarImageCalls ProcessPipeCall.physicalFreshScalar
      ProcessPipeCall.StrongUnselectedFresh.proved)
    (ProcessPipeVector.vectorImages ProcessPipeVector.vectorPlans)
    VmImage.images

end Harness.Proofs.Headline
