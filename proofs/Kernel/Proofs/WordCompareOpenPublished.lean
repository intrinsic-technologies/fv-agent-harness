import Kernel.Proofs.WordCompareOpenPublish
import Kernel.Proofs.WordCompareOpenOfileEnds

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Publish
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.Ramfs (inRegions_head RamfsInv)
open Direct.FsRecovery (descriptor_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

local notation "lm" => KernelLinkMap.pinned
variable {p : Fin 16} {d : Fin 32} {j : Fin 128} {x y : View} {r : Regs}

def writes (p : Fin 16) (d : Fin 32) : List Prelude.MemoryRegion :=
  [⟨(fdAddr lm p d).toNat,3⟩]

theorem frame (m : Ram) (p : Fin 16) (d : Fin 32) (j : Fin 128) (flags : Addr) :
    RamWriteFrame m (update m p d j flags) (writes p d) := by
  have := descriptor_nat p d
  have plus : (fdAddr lm p d + 2).toNat = (fdAddr lm p d).toNat + 2 :=
    addr_sum _ 2 (by omega)
  unfold writes update
  refine ((RamWriteFrame.refl _ _).memStore _ ?_).memStore _ ?_ <;>
    exact inRegions_head (by dsimp only; omega)

theorem low (p : Fin 16) (d : Fin 32) : ∀ w ∈ writes p d, w.start + w.size ≤ 0x211d60 := by
  have := descriptor_nat p d
  intro w hw
  obtain rfl := List.mem_singleton.mp hw
  dsimp only
  omega

theorem Post.saved (h : Post x p d j y) (before : Saved r x.ram) : Saved r y.ram := by
  apply before.frame
  rw [h.ram]
  intro a ha
  apply (frame x.ram p d j x.regs[3]).outside
  have := descriptor_nat p d
  simp only [writes,outside_cons,outside_nil]
  unfold Window at ha
  omega

structure Complete (r : Regs) (x : View) (p : Fin 16) (d : Fin 32) (j : Fin 128)
    (y : View) : Prop where
  pc : y.pc = 0x200cae
  sp : y.regs[4] = 0x123ff20
  ax : y.regs[0] = bump d.val
  bx : y.regs[3] = r[3]
  bp : y.regs[5] = r[5]
  r12 : y.regs[12] = r[12]
  r13 : y.regs[13] = r[13]
  r14 : y.regs[14] = r[14]
  r15 : y.regs[15] = r[15]
  ram : y.ram = update x.ram p d j x.regs[3]

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Publish
