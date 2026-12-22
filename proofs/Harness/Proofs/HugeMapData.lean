import Harness.Proofs.HugeRange
import Harness.Proofs.VmMapOps
import Harness.Proofs.VmZero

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

open Kernel.Spec.PageTable

structure HugeMapData (r : KernelRun) (k : Nat) (root : Word) (s : Fin 16) (i : Nat) : Prop where
  lt : i < Hybrid.hugePages s
  base : IsRoot root
  paths : kernelPaths s (M r k)
  row : HugeData s (M r k)
  rd : Backed (M r k) (hugePde s i) 8
  direct : Direct.Mapped r k root
  page : ∀ j < 512, PhysPage (M r k) (hugePhys s i + num (4096*j))

def hugeMapMask (s : Fin 16) (i : Nat) (sp : Word) (y : Nat) :=
  localStack sp y ∨ area (hugePhys s i) hugePageSize y ∨ pairMask s (hugePde s i) y

structure HugeInstalled (r : KernelRun) (l : Nat) (s : Fin 16) (i : Nat) (old : Word) : Prop where
  entry : D r l (hugePde s i) 64 = hugePhys s i ||| 0xe7
  pages : mappedCount r l s = old + 512
  zero : Zeroed (M r l) (hugePhys s i) hugePageSize
  paths : kernelPaths s (M r l)

def hugeMapEffect (r : KernelRun) (k l : Nat) (s : Fin 16) (i : Nat) (sp : Word) : Prop :=
  if hugeAbsent (M r k) s i then HugeInstalled r l s i (mappedCount r k s)
  else Trail r k l (localStack sp)

theorem HugeMapData.low {A : Nat → Prop} (d : HugeMapData r k root slot i) (tr : Trail r k l A)
    (bound : ∀ y, A y → 0x1200000 ≤ y ∧ y < 0x1600000) :
    HugeMapData r l root slot i ∧ (hugeAbsent (M r l) slot i ↔ hugeAbsent (M r k) slot i) := by
  have low : ∀ y, A y → y < 0x1600000 := fun y hit => (bound _ hit).2
  have lt := Nat.lt_of_lt_of_le d.lt (Hybrid.hugePages_le slot)
  have pde := hugePdeBounds slot lt
  obtain ⟨rd,miss⟩ := moveHugePde tr lt d.rd (by
    intro y hy hit
    have := low y hit
    unfold area at hy
    omega)
  refine ⟨⟨d.lt,d.base,kernelPathsOfTrail d.paths tr low,?_,rd,mappedLow d.direct tr low,
    fun j hj => (d.page j hj).move (tr.high low)⟩,miss⟩
  exact d.row.preserve (fun x hx => tr.byte x (.inl (by omega)) (fun hit => by have := bound _ hit; omega))

theorem hugePhysByte (lt : i < Hybrid.hugePages slot) (j : Nat) (hj : j < hugePageSize) :
    (hugePhys slot i + num j).toNat = (hugePhys slot i).toNat+j ∧
    remoteByte (hugePhys slot i + num j) := by
  have ⟨_,_,lo,hi⟩ := hugePhysBounds lt
  have eq : (hugePhys slot i + num j).toNat = (hugePhys slot i).toNat+j := by
    rw [BitVec.toNat_add,Transfer.wordNat (by omega),Nat.mod_eq_of_lt (by omega)]
  exact ⟨eq,.inr (by omega)⟩

theorem HugeInstalled.after {old : Word} (ins : HugeInstalled r k slot i old)
    (tr : Trail r k l noWrite) (lt : i < Hybrid.hugePages slot) :
    HugeInstalled r l slot i old := by
  have hi := Nat.lt_of_lt_of_le lt (Hybrid.hugePages_le slot)
  refine ⟨(sameHugeWord tr hi slot (fun _ _ z => z)).trans ins.entry,
    (countRead tr slot).trans ins.pages,?_,kernelPathsOfTrail ins.paths tr (fun _ z => False.elim z)⟩
  intro j hj
  rw [tr.byte _ (.inr (hugePhysByte lt j hj).2) (fun z => z)]
  exact ins.zero j hj

end VmClock
end JobChannel.HTTPS.Agent.Low
