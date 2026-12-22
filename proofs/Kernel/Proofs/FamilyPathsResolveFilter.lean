import Kernel.Proofs.FsRunResolvePost

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a c : PlatformState} {k l : Nat} {s ret : Addr} {i : Fin 16} {x y : View}

theorem Post.filter (h : Post x s ret y) (st : Stack s)
    (buf : Buffer x.regs[2]) (name : NameBuf x.regs[9]) (out : Outputs x s) :
    Frame (Window 0x62a9c0 22) x.ram y.ram := by
  have := st.lo
  have := buf.2
  have := name.2
  have := out.dirLo
  have := out.inoLo
  apply h.frame.mono
  intro p hp
  unfold Window at hp
  unfold outside scratchSafe OutsideCopy Window
  omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
