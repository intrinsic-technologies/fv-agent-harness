import Kernel.Proofs.FamilyVectorsPollLoop
import Kernel.Proofs.SlotStackCert
import Kernel.Proofs.SysTransitionStoreTick
import Kernel.Proofs.AssemblyPhysicalLeaf

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.StackCopy (KStack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev WideKeep : Addr → Prop := Direct.NetRun.DenialVisit.Widen ParkKeep

variable {p : Addr}

theorem WideKeep.bounds (hp : WideKeep p) : 0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x62a9e2 := by
  rcases hp with park | pass
  · have := park.bounds; omega
  · have := pass.bounds; omega

theorem widen_kfree (hp : WideKeep p) : ¬ KStack p := by
  have := hp.bounds
  unfold KStack
  omega

theorem widen_klow (hp : WideKeep p) : p.toNat < 2^32 := by
  have := hp.bounds
  omega

theorem widen_nmi (hp : WideKeep p) : ¬ NmiFrameBytes awsInterruptProfile p := by
  have := hp.bounds
  rw [InterruptFrame.inside]
  omega

end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.SysTransition (WideKeep)
set_option autoImplicit false

theorem widen_array {t : Addr} (st : Stack t) {n : Nat} (hn : n < 256) :
    ¬ WideKeep (t - 344#64 + bump n) := by
  intro hp
  have hb := hp.bounds
  have a := st.arr_nat n (by omega)
  have := st.lo
  rw [a] at hb
  omega

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
