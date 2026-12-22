import Kernel.Proofs.FlowCertAdminBytes
import Kernel.Proofs.FlowCertDma
import Kernel.Proofs.Loop
import Kernel.Proofs.NicBarRead

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals

def hostRecord (m : Ram) := tabulateBytes 196 (fun i => (peek m (bump (0x1608000+i))).getD 0)

def HostBacked (m : Ram) := ∀ p, Window 0x1608000 196 p → (peek m p).isSome

variable {m n : Ram} {off len : Nat} {f : Nat → UInt8}

theorem DmaBacked.host (h : DmaBacked m) : HostBacked m := by
  intro p hp
  apply h
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  unfold Window at hp
  omega

theorem HostBacked.frame (h : HostBacked m) (fr : Frame (Window 0x1608000 196) m n) :
    HostBacked n := by
  intro p hp
  rw [fr p hp]
  exact h p hp

theorem HostBacked.read (h : HostBacked m) :
    readBytes m 0x1608000 196 = some (hostRecord m) := by
  have size : (hostRecord m).size = 196 := tabulateSize _ _
  rw [← size]
  apply NicBar.readBytes_eq
  intro i hi
  rw [size] at hi
  have pres := h (bump (0x1608000+i)) (by
    unfold Window bump; rw [addr_nat (by omega)]; omega)
  rw [hostRecord,tabulateGet _ hi]
  change peek m (bump (0x1608000+i)) = _
  exact (Option.getD_of_ne_none (Option.isSome_iff_ne_none.mp pres) 0).symm

end Kernel.Proofs.Direct.FlowCert
