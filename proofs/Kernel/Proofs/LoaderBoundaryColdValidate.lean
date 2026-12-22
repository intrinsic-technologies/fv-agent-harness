import Kernel.Proofs.LoaderBoundaryColdMiddle
import Kernel.Proofs.UserCopyRunBootStack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.ElfLoader RoleLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {r : Role} {x y z : View}

theorem enter_load (pc : x.pc = 0x20160e) (ok : x.regs[0] = 0)
    (sp : x.regs[4] = 0x123ff50) (bp : x.regs[5] = 0x123ff90)
    (bx : x.regs[3] = proc r.slot) (namePtr : x.regs[14] = r.argv0)
    (code : Immutable x.ram) (v : ValidatedElf x.ram (elfSrcSize x.ram 0x123ff68) 0x123ff50)
    (d : ProcRecovery.Source.Module w r 0x123ff68 x.ram)
    (layout : UserMap.LayoutWords x.ram) (cur : memLoad x.ram 0x20d1f0 32 = 0xffffffff)
    (memory : Registry.BootMemory x.ram) (rows : Registry.Loading (r.slot.val+1) x.ram)
    (present : Direct.Present x.ram) : Guard (argCost r + 131112) x (LoadReady w r x) := by
  have setup := Checked.RoleLoader.Cold.commit_call pc ok sp bp bx namePtr code
  refine (Journal.guard_present setup present).bind (m := 131112) fun t h => ?_
  have save := Checked.UserCopy.Boot.saveAt (s := 0x123fef0+40)
    Registry.PC.Checked.RoleLoader.commit_pushes h.1.pc h.1.sp boot_stack.saved (by decide)
  refine (Journal.guard_present save h.2).bind (m := 131105) fun u done => ?_
  exact load_after_save h.1 v d layout cur memory rows done.1 done.2

end Kernel.Proofs.Direct.LoaderBoundary.Direction
