import Kernel.Proofs.FamilyVectorsPollChain
import Kernel.Proofs.HighCertTrapPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {a b d : PlatformState} {D : Addr → Prop}
  {Q : View → Prop}

structure Through (w : InitialWorld) (e : PlatformEnv) (a d : PlatformState) : Prop where
  ready : HighCert.Ready w e d
  seg : Trap.Segments d
  kept : Kept a d
  data : DataKept a d
  caches : Trap.Caches a d
  backing : Direct.HighCert.Backing a.cpu.external d.cpu.external
  avail : restricted w d.cpu.external

theorem Through.extend (t : Through w e a b) (res : HighCert.TrapResult D w e b Q d)
    (hm : restricted w d.cpu.external) : Through w e a d :=
  ⟨res.1,res.2.1,t.kept.trans res.2.2.1,t.data.trans res.2.2.2.1,
    t.caches.trans res.2.2.2.2.1,fun p hp => res.2.2.2.2.2.1 p (t.backing p hp),hm⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
