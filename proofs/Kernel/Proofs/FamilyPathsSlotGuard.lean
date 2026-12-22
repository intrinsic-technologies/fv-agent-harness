import Kernel.Proofs.FamilyPathsDirectGuard
import Kernel.Proofs.NicAdminMacFollowSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a c : PlatformState} {k : Nat} {o : StepObs} {C : Prop}
    {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem SlotEdgeK.protected (hb : Booted pin w e b) (atK : traceWith e sig b k = a)
    (edge : Edge e sig k a c o) (s : SlotEdgeK C D J w e sig k a c o) (hc : C) :
    Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) a) := by
  rcases s hc with mem | ⟨x,pc,op,wit,site⟩ | pause
  · exact mem b hb atK
  · exact wit.protectedDirect hb atK edge site
  exact (Direct.NetRun.kernel_guard hb atK edge (.inl pause.slot)).1

end Kernel.Proofs.Direct.SlotModel.HighCert
