import Harness.Proofs.VmRemove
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

def unmapIndex (v : Word) := (v.toNat - 0x100000000) / 4096
def unmapPages (n : Word) := (n.toNat + 4095) / 4096
instance (v len : Word) : Decidable (unmapValid v len) := by unfold unmapValid; infer_instance

theorem roundRange {v len : Word} (ok : unmapValid v len) :
    v = vaAt (unmapIndex v) ∧
    (len + 4095) &&& 0xfffffffffffff000 = num (4096 * unmapPages len) ∧
    unmapIndex v + unmapPages len ≤ 16384 ∧ 0 < unmapPages len := by
  unfold unmapValid inWindow at ok
  have nz : len.toNat ≠ 0 := by
    intro z
    exact ok.2.1 (BitVec.eq_of_toNat_eq z)
  unfold unmapIndex unmapPages
  refine ⟨?_,?_,by omega,by omega⟩
  · apply BitVec.eq_of_toNat_eq
    rw [vaNat _ (by omega)]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,Transfer.maskNat _ _ 52 (by decide) (by decide),
      BitVec.toNat_add,Transfer.wordNat (by omega)]
    change ((len.toNat + 4095) % 2^64 / 2^12 % 2^52) * 2^12 = _
    omega

theorem unmapStackAbove (tr : Trail r k l (unmapMask slot i n sp))
    (bd : i+n ≤ 16384) (room : 0x1200000 ≤ sp.toNat) :
    Above (M r l) (M r k) sp := by
  intro x lo hi
  apply tr.byte x (.inl hi)
  rintro (stack|hit)
  · exact Nat.not_lt_of_ge lo stack.2
  have := touchedBounds slot bd hit
  have field := fieldNat slot (j := 760) (by decide)
  unfold area at *
  omega

end VmClock
end JobChannel.HTTPS.Agent.Low
