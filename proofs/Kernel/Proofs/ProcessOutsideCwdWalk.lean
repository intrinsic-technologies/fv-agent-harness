import Kernel.Proofs.ProcessOutsideWaitReply
import Kernel.Proofs.VisitGetcwdFilter

namespace Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem pathStore {a : Addr} {v : BitVec 8}
    (lo : 0x629300 ≤ a.toNat) (hi : a.toNat < 0x629400) :
    Avoids Save.Protected (Write.store a v).journal :=
  Save.protect (SlotModel.VisitGetcwd.Framed.pathStore lo hi) (by omega) (.inr lo)

outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk getcwdDenied
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk getcwdNoEnt
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk getcwdFrame
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk getcwdRootCall
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk getcwdUnwind
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk getcwdRootBad
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk getcwdRootEinval
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk getcwdCopiedTail
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk getcwdCopiedReturn
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk tailCall
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk tailEinval
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk subdirSetup
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk memcpyEntry
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk memcpyRestore
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk levelStart
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk levelFit
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk levelNoFit
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk start
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk Loop.step
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk Loop.found
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk Loop.last
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk strnlen_short
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk strnlen_full
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk strnlen_cost
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk slash
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk memcpyCycle
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk memcpyGetcwd
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk levelRoot
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk levelDeep
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk levelNextMem
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk doneToAfterK
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk headToDoneK
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk levelStepXK
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitGetcwd.Framed
  Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk loopRunK

end Kernel.Proofs.Direct.ProcessOutside.Cwd.Walk
