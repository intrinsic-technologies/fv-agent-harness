import Kernel.Proofs.SlotModelHistoryPid
import Kernel.Proofs.SysTransitionDelivery
import Kernel.Proofs.UserAllocRunMunmapEntry

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh Rejected Answer number pushed
  popped_keep AtDispatchEntry IssuedCall)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.UserAlloc (alignment_jump aligned_iff)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

slot_history Safe.routeMunmap
slot_history Safe.tail2083c2

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k n : Nat} {b a : PlatformState} {i : Fin 16} {ip : Addr}
  {s : TraceStates} {x u : View}

def einval : Addr := 0xffffffffffffffea

structure MunmapBad (rs : Direct.ProcessRun.Regs) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x200cae
  value : z.regs[0] = einval
  sp : z.regs[4] = rs[4]+8
  keep : KeepsRegs [0,4] rs z.regs
  ram : z.ram = memStore m 0x123ff10 rs[5]

theorem retWord {m : Ram} (ret : memLoad m 0x123ff18 64 = 0x200cae) (v : Addr) :
    memLoad (memStore m 0x123ff10 v) 0x123ff18 64 = 0x200cae := by
  rw [read_past _ _ _ _ _ (by unfold Separate; decide)]
  exact ret

theorem shlZero (f : StatusFlags) (o af : Bool) (a : Addr) :
    condHolds 5#4 (shlSpec f o af 52 a).2 = !(a <<< 52 == 0) := rfl

theorem testZero (f : Bool) (v : Addr) : condHolds 4#4 (testSpec f v v) = (v == 0) :=
  Form.test_equal _ _

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
