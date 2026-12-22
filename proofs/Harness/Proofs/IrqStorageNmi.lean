import Harness.Proofs.IrqStorageMemory
import Harness.Proofs.IrqCore

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low

open X86.Machine Kernel.Spec.Platform IrqMemory Ramfs Channel
open Sched (M)
variable {r : KernelRun} {k l : Nat}

theorem IrqMemory.Agree.of_nmiBurst (h : NmiBurst r k l) : Agree (M r l) (M r k) :=
  fun x p out => h.ram x p (by unfold Ist2Frame; omega)

theorem NmiBurst.storage (h : NmiBurst r k l) (inv : RamfsInvariants (M r k))
    (pages : ReadPool (M r k)) :
    RamfsInvariants (M r l) ∧ ReadPool (M r l) ∧
      (∀ i, inodeBytes (M r l) i = inodeBytes (M r k) i) ∧
      (∀ i, FileLink (M r k) i → FileLink (M r l) i) ∧
      (∀ (io : KernelBuffer) n, n ≤ 8388608 →
        buffer (M r l) io.byte n = buffer (M r k) io.byte n) := by
  have a := Agree.of_nmiBurst h
  obtain ⟨inv',pages',same⟩ := a.filesystem inv pages
  exact ⟨inv',pages',same,fun _ => a.fileLink,fun io _ => a.kernelBuffer io⟩

end JobChannel.HTTPS.Agent.Low
