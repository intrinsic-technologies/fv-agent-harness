import Kernel.Proofs.NicAdminMacTrapSlot
import Kernel.Proofs.SysTransitionSlotReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k : Nat} {o : StepObs} {C : Prop}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem SlotEdge.protected (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (edge : Edge e sig k a c o) (s : SlotEdge C D J w e sig k a c o) (hc : C)
    (back : UserRun.TrapBacked a.cpu.external) :
    Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) a) := by
  rcases s hc with mem | ⟨x,pc,op,wit,site⟩ | p
  · exact mem b hb atK
  · have pcEq : a.cpu.RIP = pc := wit.same.pc.trans wit.ip
    exact (directGuard hb atK edge wit.ready.toReady back wit.clear (pcEq ▸ site)
      (site.stable wit.same.direct wit.guard).1).1
  · exact (RunGuardCold.parkTrapGuard hb atK edge (.inl p)).1

end Kernel.Proofs.Direct.SlotModel.SysTransition
