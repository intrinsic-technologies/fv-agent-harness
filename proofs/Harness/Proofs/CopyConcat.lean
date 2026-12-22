import Harness.Proofs.CopyPages

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

namespace Direct
open X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
variable {pa va : Word} {mem : Ram}
open Pipes
variable {l u : Nat} {P Q : Word → Prop} {w z : Word}
open Loop Transfer
variable {src dst : Nat → Word} {len : Nat} {y : Word}
variable {sp ret : Word}

variable {cut : Nat}

def rest (src : Nat → Word) (i : Nat) := fun j => src (i+j)

theorem Range.restOf (a : Range mem src n) (lt : cut < n) : Range mem (rest src cut) (n-cut) := by
  refine ⟨fun j hj => a.place _ (by omega : cut+j < n),fun j hj =>
    a.present _ (by omega : cut+j < n),?_⟩
  intro j hj
  unfold rest
  rw [Nat.add_zero,←a.linear cut lt,BitVec.add_assoc,num_add,a.linear _ (by omega)]

theorem Batch.restOf (b : Batch mem src dst n) (lt : cut < n) :
    Batch mem (rest src cut) (rest dst cut) (n-cut) := by
  refine ⟨b.source.restOf lt,b.target.restOf lt,?_,?_⟩
  · intro i hi j hj
    exact b.separate (cut+i) (by omega) (cut+j) (by omega)
  · intro i hi j hj e
    exact Nat.add_left_cancel (b.unique (cut+i) (by omega) (cut+j) (by omega) e)

theorem Moved.append (b : Batch (r.state k).cpu.external src dst n) (le : cut ≤ n)
    (left : Moved r k l src dst cut P)
    (right : Moved r l u (rest src cut) (rest dst cut) (n-cut) P)
    (scratch : ∀ i < n, ¬ P (src i) ∧ ¬ P (dst i)) : Moved r k u src dst n P := by
  refine ⟨(left.flow.join right.flow).allow ?_,?_⟩
  · intro x hx
    rcases hx with (p | ⟨j,hj,hx⟩) | (p | ⟨j,hj,hx⟩)
    · exact .inl p
    · exact .inr ⟨j,by omega,hx⟩
    · exact .inl p
    · exact .inr ⟨cut+j,by omega,hx⟩
  · intro i hi
    by_cases early : i < cut
    · refine (right.flow.frame _ (b.target.place i hi).protectedByte ?_).trans
        (left.copied i early)
      rintro (p | ⟨j,hj,eq⟩)
      · exact (scratch i hi).2 p
      · have := b.unique i hi (cut+j) (by omega) eq
        omega
    · have atDst := right.copied (i-cut) (by omega)
      unfold rest at atDst
      rw [Nat.add_sub_of_le (by omega : cut ≤ i)] at atDst
      refine atDst.trans (left.flow.frame _ (b.source.place i hi).protectedByte ?_)
      rintro (p | ⟨j,hj,eq⟩)
      · exact (scratch i hi).1 p
      · exact b.separate i hi j (by omega) eq

theorem Moved.table (mv : Moved r k l src dst n (StackPart sp))
    (b : Batch (r.state k).cpu.external src dst n) (bound : sp.toNat ≤ 0x1600000)
    (x : Word) (hx : TableBytes c6iMetalLayout x) :
    (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]? := by
  apply mv.flow.frame x (.inr (.inl hx))
  rintro (h | ⟨i,hi,rfl⟩)
  · have low : 0x1a00000 ≤ x.toNat := hx.1
    exact Nat.not_lt_of_ge (by omega) h.2
  · exact (b.target.place i hi).noTable hx

theorem Moved.row (mv : Moved r k l src dst n (StackPart sp))
    (b : Batch (r.state k).cpu.external src dst n)
    {who : Fin 16} (row : BulkRow who (r.state k).cpu.external) :
    BulkRow who (r.state l).cpu.external := by
  have eq (x : Word) (lo : x.toNat < 0x220000) :
      (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]? := by
    apply mv.flow.frame x (.inl (by omega))
    rintro (h | ⟨i,hi,rfl⟩)
    · have := h.1; omega
    · have := (b.target.place i hi).bounds.1; omega
  exact row.preserve eq

end Direct
end JobChannel.HTTPS.Agent.Low
