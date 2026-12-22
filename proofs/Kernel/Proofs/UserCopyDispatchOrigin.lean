import Kernel.Proofs.UserCopyDispatchTrace
import Kernel.Proofs.UserCopyReplay
import Kernel.Proofs.AssemblyDriverFramedOrigin

namespace Kernel.Proofs.Direct.CopyGuard.Dispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem BodySite.stamp (pc : Addr) (op : Form) (site : SlotModel.Site pc op)
    (_ok : (pc == 0x202310) = false) (mx : ∀ s, (op.book s).MXCSR = s.MXCSR)
    (other : (pc == 0x202310 || pc == 0x208280 || pc == 0x205b90 ||
      pc == 0x205970 || pc == 0x205db0) = false) : BodySite pc op := ⟨site,other,mx⟩

copy_replay Kernel.Proofs.CopyOrigin [
  Kernel.Proofs.Direct.NetRun.Pid.Checked => Kernel.Proofs.Direct.CopyGuard.Dispatch.BodySite,
  Kernel.Proofs.Direct.NetRun.Pid.stamp => Kernel.Proofs.Direct.CopyGuard.Dispatch.BodySite.stamp
] in Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedOrigin

theorem origin [Kernel.Proofs.NetworkConfig] {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View}
    (src : Origin s j i ip x) : Tracked i Driver.Framed.Protected 162 x (Fresh i x) :=
  Tracked.body
    (Kernel.Proofs.CopyOrigin.Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedOrigin src)

theorem protectedFramed (p : Addr) (h : Driver.Framed.Protected p) : Protected p := by
  rcases h with ((g|f)|miss)|words
  · exact .inl g
  · exact .inr (.inl (Nat.lt_trans (Registry.file_bounds f).2 (by decide)))
  · have := miss.bounds
    right; omega
  · have := words.bounds
    right; omega

end Kernel.Proofs.Direct.CopyGuard.Dispatch
