import Kernel.Proofs.ProcessOutsideRule

namespace Kernel.Proofs.Direct.ProcessOutside.Save
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

outside_driver LoaderBoundary.protectedFirstPush
outside_driver LoaderBoundary.protectedSaveRsp
outside_driver LoaderBoundary.protectedPivot
outside_driver LoaderBoundary.protectedLoadRsp
outside_driver LoaderBoundary.protectedPushHeader
outside_driver LoaderBoundary.protectedHeader
outside_driver LoaderBoundary.protectedLow
outside_driver LoaderBoundary.protectedHigh
outside_driver LoaderBoundary.protectedEntry
outside_driver LoaderBoundary.protectedActive
outside_driver LoaderBoundary.protectedSaveArgs
outside_driver LoaderBoundary.protectedCallSave
outside_driver LoaderBoundary.protectedCallTarget
outside_driver LoaderBoundary.protectedSavePrologue
outside_driver LoaderBoundary.protectedCopyWord
outside_driver LoaderBoundary.protectedSaveReturn
outside_driver LoaderBoundary.protectedSaveFrame
outside_driver LoaderBoundary.protectedTarget
outside_driver LoaderBoundary.protectedOrigin

theorem inside (p : Addr) (h : Protected p) : CopyGuard.Dispatch.Protected p := by
  rcases h with old | fresh
  · exact CopyGuard.Dispatch.protectedFramed p old
  unfold FsRun.Metadata Window at fresh
  exact .inr (.inl (by omega))

abbrev Proof := Direct.LoaderBoundary.AvoidCert Protected Driver.Framed.FilePC.Mark

copy_replay Kernel.Proofs.OutsideDriver [
  Kernel.Proofs.Direct.NetRun.Pid.Checked =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.stamp
] in Kernel.Proofs.Direct.ProcessOutside.Save.LoaderBoundary.protectedOrigin

copy_replay Kernel.Proofs.OutsideFiles [
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Protected =>
    Kernel.Proofs.Direct.ProcessOutside.Save.Protected,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Proof =>
    Kernel.Proofs.Direct.ProcessOutside.Save.Proof,
  Kernel.Proofs.Direct.CopyGuard.Dispatch.protectedFramed =>
    Kernel.Proofs.Direct.ProcessOutside.Save.inside,
  Kernel.Proofs.FileDriver.Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedOrigin =>
    Kernel.Proofs.OutsideDriver.Kernel.Proofs.Direct.ProcessOutside.Save.LoaderBoundary.protectedOrigin
] in Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.dispatch
     Kernel.Proofs.Direct.ProcessFiles.denied

end Kernel.Proofs.Direct.ProcessOutside.Save
