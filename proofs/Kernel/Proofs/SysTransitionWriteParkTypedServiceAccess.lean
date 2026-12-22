import Kernel.Proofs.NicAdminMacWriteFilter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j : Nat} {a b c : PlatformState} {i : Fin 16} {s ret : Addr} {D : Addr → Prop}

theorem writeFilterFrame (src : DwordCompare.Write.Source w i s ret (view a))
    (res : HighCert.TrapResult D w e a (DwordCompare.Write.RawPost w (view a) i s ret) c) :
    Frame DwordCompare.Write.FilterDriverWindow a.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,_,_,y,out,rel,_⟩ := res
  exact (out.filterDriver src).trans (rel.mem.mono fun _ hp =>
    Direct.HighCert.Support.inputs _ (SlotModel.Workspace.input (.inl ⟨by have := hp.1; omega,
      by have := hp.2; omega⟩)))

end Kernel.Proofs.Direct.SlotModel.SysTransition
