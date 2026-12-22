import Harness.Proofs.VmHugeGrowth
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

variable {j m u : Nat}

structure HugeMaps (r : KernelRun) (k l : Nat) (root : Word) (s : Fin 16) (sp : Word)
    (start stop : Nat) : Prop where
  trail : Trail r k l (hugeVmMask s sp start stop)
  calls : ∀ v, start ≤ v → v < stop → ∃ a b ret, k ≤ a ∧ b ≤ l ∧
    Here r a root 0x207930 ∧ R r a 7 = proc s ∧ R r a 6 = hugeVaAt v ∧
    Returned r a b root ret (down sp 8) 0 (hugeMapMask s v (down sp 8)) ∧
    (hugeAbsent (M r a) s v ↔ hugeAbsent (M r k) s v) ∧ hugeMapEffect r a b s v (down sp 8)

theorem HugeMaps.start : HugeMaps r k k root slot sp i i :=
  ⟨Trail.refl,fun _ lo hi => False.elim (Nat.not_lt_of_ge lo hi)⟩

theorem HugeMaps.post (a : HugeMaps r k l root slot sp i j) (tr : Trail r l m noWrite) :
    HugeMaps r k m root slot sp i j := by
  refine ⟨a.trail.after tr,?_⟩
  intro v lo hi
  obtain ⟨p,q,ret,le,le',z⟩ := a.calls v lo hi
  exact ⟨p,q,ret,le,Nat.le_trans le' tr.order,z⟩

end VmClock
end JobChannel.HTTPS.Agent.Low
