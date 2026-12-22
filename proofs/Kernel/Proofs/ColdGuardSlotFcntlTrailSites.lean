import Kernel.Proofs.ColdGuardSlotFcntlTrail
import Kernel.Proofs.ColdGuardSlotFcntlReplay
import Kernel.Proofs.FsRecoveryForkBranch
import Kernel.Proofs.LoaderBoundaryCert

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Proofs.Direct.FsRun (lm)

fcntl_trace Trail.weaken from Cert.weaken
fcntl_trace Trail.atPc from Cert.atPc
fcntl_trace Trail.jcc from Cert.jcc
fcntl_trace Trail.jump from Cert.jump
fcntl_trace Trail.retTo from Cert.retTo

fcntl_read ip202ec0 from Fcntl.ip202ec0
fcntl_read ip202ec7 from Fcntl.ip202ec7
fcntl_read ip202ecb from Fcntl.ip202ecb
fcntl_read ip202ecd from Fcntl.ip202ecd
fcntl_read ip202ed2 from Fcntl.ip202ed2
fcntl_read ip202ed9 from Fcntl.ip202ed9
fcntl_read ip202edc from SlotModel.WordCompare.ip202edc
fcntl_read ip202ee0 from Fcntl.ip202ee0
fcntl_read ip202ee4 from Fcntl.ip202ee4
fcntl_read ip202ee8 from Fcntl.ip202ee8
fcntl_read ip202eec from Fcntl.ip202eec
fcntl_read ip202eef from Fcntl.ip202eef
fcntl_read ip202ef1 from Fcntl.ip202ef1
fcntl_read ip202ef2 from Fcntl.ip202ef2
fcntl_read ip202ef9 from Fcntl.ip202ef9
fcntl_read ip202efd from Fcntl.ip202efd
fcntl_read ip202eff from Fcntl.ip202eff
fcntl_read ip202f02 from Fcntl.ip202f02
fcntl_read ip202f04 from Fcntl.ip202f04
fcntl_read ip202f08 from Fcntl.ip202f08
fcntl_read ip202f0a from Fcntl.ip202f0a
fcntl_read ip202f0c from Fcntl.ip202f0c
fcntl_read ip202f14 from Fcntl.ip202f14
fcntl_read ip202f17 from Fcntl.ip202f17
fcntl_read ip202f18 from Fcntl.ip202f18
fcntl_read ip202f1c from Fcntl.ip202f1c
fcntl_read ip202f1e from Fcntl.ip202f1e
fcntl_read ip202f25 from Fcntl.ip202f25
fcntl_read ip202f27 from SlotModel.WordCompare.Alloc.Inline.ip202f27
fcntl_read ip202f2b from SlotModel.WordCompare.Alloc.Inline.ip202f2b
fcntl_read ip202f2d from SlotModel.WordCompare.Alloc.Inline.ip202f2d
fcntl_read ip202f30 from SlotModel.WordCompare.ip202f30
fcntl_read ip202f39 from SlotModel.WordCompare.Alloc.Inline.ip202f39
fcntl_read ip202f3b from SlotModel.WordCompare.Alloc.Inline.ip202f3b
fcntl_read ip202f3e from SlotModel.WordCompare.Alloc.Inline.ip202f3e
fcntl_read ip202f41 from SlotModel.WordCompare.Alloc.Inline.ip202f41
fcntl_read ip202f43 from SlotModel.WordCompare.Alloc.Inline.ip202f43
fcntl_read ip202f4a from SlotModel.WordCompare.Alloc.Inline.ip202f4a
fcntl_read ip202f4c from Fcntl.ip202f4c
fcntl_read ip202f54 from Fcntl.ip202f54
fcntl_read ip202f56 from Fcntl.ip202f56
fcntl_read ip202f59 from Fcntl.ip202f59
fcntl_read ip202f62 from Fcntl.ip202f62
fcntl_read ip202f64 from Fcntl.ip202f64
fcntl_read ip202f65 from SlotModel.WordCompare.Alloc.Inline.ip202f65
fcntl_read ip202f68 from SlotModel.WordCompare.Alloc.Inline.ip202f68
fcntl_read ip202f6b from SlotModel.WordCompare.Alloc.Inline.ip202f6b
fcntl_read ip202f6e from Fcntl.ip202f6e
fcntl_read ip202f7b from Fcntl.ip202f7b
fcntl_read ip202f82 from Fcntl.ip202f82
fcntl_read ip202f86 from Fcntl.ip202f86
fcntl_read ip202f88 from Fcntl.ip202f88
fcntl_read ip202f91 from Fcntl.ip202f91
fcntl_read ip202f9a from Fcntl.ip202f9a
fcntl_read ip202f9d from Fcntl.ip202f9d
fcntl_read ip202f9f from Fcntl.ip202f9f
fcntl_read ip202faa from Fcntl.ip202faa
fcntl_read ip202fad from Fcntl.ip202fad
fcntl_read ip202fb6 from Fcntl.ip202fb6
fcntl_read ip202fb8 from Fcntl.ip202fb8
fcntl_read ip202fe5 from Fcntl.ip202fe5
fcntl_read ip202fe9 from Fcntl.ip202fe9
fcntl_read ip202ffd from Fcntl.ip202ffd
fcntl_read ip203001 from Fcntl.ip203001
fcntl_read ip203002 from Fcntl.ip203002
fcntl_read ip203004 from Fcntl.ip203004
fcntl_read ip203006 from Fcntl.ip203006
fcntl_read ip203008 from Fcntl.ip203008
fcntl_read ip20300a from Fcntl.ip20300a
fcntl_read ip20300b from Fcntl.ip20300b

fcntl_trace checkBound from FsRun.Fcntl.checkBound
fcntl_trace checkWord from FsRun.Fcntl.checkWord
fcntl_trace testResult from FsRun.Fcntl.testResult
fcntl_trace lookup from FsRun.Fcntl.lookup
fcntl_trace highCmd from FsRun.Fcntl.highCmd
fcntl_trace lowCmd from FsRun.Fcntl.lowCmd
fcntl_trace route from FsRun.Fcntl.route
fcntl_trace AtRet.finish from FsRun.Fcntl.AtRet.finish
fcntl_trace get from FsRun.Fcntl.get
fcntl_trace load from FsRun.Fcntl.load
fcntl_trace checkFree from FsRun.Fcntl.checkFree
fcntl_trace restore from FsRun.Fcntl.restore

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History
