import Kernel.Proofs.RoleLoaderExecInodeRoundCost
import Kernel.Proofs.ProcRecoveryLoadFill
import Kernel.Proofs.UserCopyRunLowPolicy

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def fragmentCostI (y : View) (n : Nat) (va len filesz off done : Addr) : Nat :=
  let c := copyCount va len filesz done
  54 + (10 + if filesz.toNat ≤ done.toNat then fillCost c
    else 10 + (11 + (2 + inodeRoundReadCost y n (done+off) c)))

variable {i : Fin 16} {src info done len va filesz off : Addr} {n j : Nat}
  {x y z x0 : View} {w : InitialWorld} {D : Addr → Prop} {m : Ram}

theorem journal_slotStores (i : Fin 16) :
    ∀ p v, journal i p v → SlotModel.UserCopy.Bulk.slotStores true i p v := by
  intro p v hp
  refine ⟨rfl,?_⟩
  unfold journal data Window at hp
  have big : 0x2000000 ≤ c6iMetalLayout.slotSize i := by
    simp only [Kernel.Spec.Layout.c6iMetalLayout]
    split <;> omega
  change (c6iMetalLayout.slotBase i).toNat ≤ p.toNat ∧
    p.toNat < (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i
  omega

theorem Progress.toI {s : Addr} (low : 192 ≤ s.toNat) (p : Progress i s done y z) :
    IProgress i s done y z := by
  refine ⟨p.toCopyHead,⟨p.change.frame.mono ?_,p.change.back⟩⟩
  rintro q ⟨stack,cell⟩
  refine ⟨?_,cell⟩
  intro hw
  apply stack
  unfold Window at *
  omega

end Kernel.Proofs.Direct.ProcRecovery.Load
