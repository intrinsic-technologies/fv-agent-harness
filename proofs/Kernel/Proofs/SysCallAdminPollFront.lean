import Kernel.Proofs.IngressRunLoad
import Kernel.Proofs.FlowCertDma

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {x : View} {p : Addr}

theorem ip209e50 (p : Addr) : HighCert.Site (fun _ => True) 0x209e50
    (IngressFilter.read8X p 0x41 0 (.sib 12 none 0 .none)) :=
  ⟨IngressFilter.read8X_ok _ _ _ _ (by unfold RexNoWPrefix; decide)
      (by unfold AddrMode.Valid; decide) rfl rfl,
    IngressFilter.fetch_local _ _ _ _ _ (fun _ _ _ => trivial),
    by change Encoded 0x209e50 [0x41,0x0f,0xb6,0x04,0x24]; decide +kernel,
    by intro s t; rfl,IngressFilter.fetch_present _ _ _ _ _ _⟩

theorem fetchGuard {code : List UInt8} {kk bits : Nat} {dst : BitVec 5} {am : AddrMode}
    (back : FlowCert.DmaBacked x.ram) (bound : Inside FlowCert.Dma p (bits/8))
    (atP : x.ea am kk = p) : (IngressFilter.fetch p code kk bits dst am).guard x :=
  ⟨atP,bound.mono (fun _ hp => .inr (.inr (.inl hp))),fun j hj => back _ (bound.byte j hj)⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
