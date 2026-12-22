import Kernel.Proofs.DmaRunBurst
import Kernel.Proofs.ServiceTailRegisters

namespace Kernel.Proofs.Direct.NicAdmin

open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {cfg : Ena.Config} {m : Ram}

abbrev attrSlot : Nat := enaAcqBase + 64

theorem acq_write (dma : cfg.dma = c6iMetalLayout.nicDma) {a : Nat}
    (lo : enaAcqBase ≤ a) (hi : a < enaAcqBase + 2048) :
    cfg.deviceWritable (BitVec.ofNat 64 a) := by
  change 0x1602000 ≤ a at lo
  change a < 0x1602800 at hi
  exact (DmaRun.target dma (a := a) (.inl ⟨lo,hi⟩)).2

theorem acq_put (dma : cfg.dma = c6iMetalLayout.nicDma)
    (s : Kernel.Proofs.Checked.Ena.Step cfg m) {a n : Nat} (f : Nat → UInt8)
    (lo : enaAcqBase ≤ a) (hi : a + n ≤ enaAcqBase + 2048) :
    let t := (List.range n).foldl (fun u j => putByte u (a+j) (f j)) s
    t.nic = s.nic ∧ t.ram = put s.ram a n f := by
  rw [← put_range]
  refine List.foldl_rel (r := fun (t : Kernel.Proofs.Checked.Ena.Step cfg m) (r : Ram) => t.nic = s.nic ∧ t.ram = r)
    (l := List.range n) (f := fun u j => putByte u (a+j) (f j))
    (g := fun r j => PhysicalMemory.write r (BitVec.ofNat 64 a + BitVec.ofNat 64 j) (f j))
    ⟨rfl,rfl⟩ ?_
  intro j hj t r h
  have hj' := List.mem_range.mp hj
  unfold putByte
  rw [dite_eq_left (acq_write dma (a := a+j) (by omega) (by omega)), ← BitVec.ofNat_add]
  exact ⟨h.1, congrArg (fun x : Ram => x.insert (BitVec.ofNat 64 (a+j)) (f j)) h.2⟩

theorem acq_field (dma : cfg.dma = c6iMetalLayout.nicDma)
    (s : Kernel.Proofs.Checked.Ena.Step cfg m) {a n : Nat} (v : Nat)
    (lo : enaAcqBase ≤ a) (hi : a + n ≤ enaAcqBase + 2048) :
    (putField s a n v).nic = s.nic ∧
    (putField s a n v).ram = put s.ram a n (Shadow.octets v) :=
  acq_put dma s (Shadow.octets v) lo hi

end Kernel.Proofs.Direct.NicAdmin
