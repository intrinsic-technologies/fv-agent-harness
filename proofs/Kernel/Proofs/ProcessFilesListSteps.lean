import Kernel.Proofs.ProcessFilesOther
import Kernel.Proofs.FamilyFilesDentsHandlerFilter
import Kernel.Spec.Guarantees.ProcessView.Files

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Listing
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees
open ProcessView.Files (Candidate Inode generation nameAt dirent)
open SlotModel (KernelHandler KernelState)
open SlotModel.FsRun.FamilyFiles
open RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false

def Staged (r : Ram) (bytes : List UInt8) : Prop :=
  ∀ t (ht : t < bytes.length), peek r (0x629980 + bump t) = some bytes[t]

def Pick (m : Ram) (dir : Inode) (pos : Nat) (z : View) : Prop :=
  (z.pc = 0x20459d ∧ ∀ u, ¬ Candidate m dir pos u) ∨
    (z.pc = 0x2044ea ∧ ∃ u : Inode, z.regs[15].setWidth 32 = BitVec.ofNat 32 u.val ∧
      Candidate m dir pos u ∧
      ∀ v, Candidate m dir pos v → (generation m u).toNat ≤ (generation m v).toNat)

def Search : Prop :=
  ∀ {w e sig b k a j m dir}, KernelHandler w e sig → SlotModel.Ready w e a →
    KernelState a → DentsCount j (view a) → (view a).pc = 0x20446b → j < 56 →
    Frame FsRun.Metadata m (view a).ram → (view a).regs[14].toNat = (dir : Inode).val →
    ∃ cost, Ordinary.Cost e sig (DentsVisit w e sig b) cost k a fun t c =>
      SegEnd w e sig b k a t c ∧ Frame Inputs (view a).ram (view c).ram ∧
      DentsCount j (view c) ∧ (view c).regs[14] = (view a).regs[14] ∧
      (view c).regs[12] = (view a).regs[12] ∧ Pick m dir (view a).regs[12].toNat (view c)

def Emit : Prop :=
  ∀ {w e sig b l h k a j slot n m bytes name} {u : Inode},
    KernelHandler w e sig → DentsInput w e slot h → restricted w h.cpu.external →
    SegEnd w e sig b l h k a → DentsBase (view h).regs (view h).ram n (view a).ram →
    DentsCount j (view a) → (view a).pc = 0x2044ea → j < 56 →
    (view a).regs[15].setWidth 32 = BitVec.ofNat 32 u.val →
    Frame FsRun.Metadata m (view a).ram → nameAt m u name →
    Staged (view a).ram bytes → bytes.length = 72*j →
    ∃ cost, Ordinary.Cost e sig (DentsVisit w e sig b) cost k a fun t c =>
      SegEnd w e sig b k a t c ∧
      DentsLoop (view h).regs (view h).ram n (j+1) (view c) ∧
      (view c).regs[14] = (view a).regs[14] ∧ (view c).regs[12] = generation m u ∧
      memLoad (view c).ram 0x123fec8 64 = memLoad (view a).ram 0x123fec8 64 ∧
      Staged (view c).ram (bytes ++ dirent m u name)

end Kernel.Proofs.Direct.ProcessFiles.Listing
