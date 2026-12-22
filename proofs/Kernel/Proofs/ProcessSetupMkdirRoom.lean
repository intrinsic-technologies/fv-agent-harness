import Kernel.Proofs.ProcessSetupMkdirFacts
import Kernel.Proofs.ProcessFilesMkdirSpace

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcessRun (Regs)
open SlotModel.FsRun SlotModel.FsRun.Paths
open SlotModel.FsRun.Paths.VisitMkdir.Signed (Room)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m : Ram} {rs : Regs} {x y z : View}

theorem Facts.save (f : Facts m) (a : Addr) {k : Nat} (v : BitVec k)
    (lo : 0x4292e8 ≤ a.toNat) (hi : a.toNat + k/8 ≤ 2^64) : Facts (memStore m a v) :=
  f.frame (Frame.afterWrite _ _ _ (.refl _) hi fun _ hp low _ =>
    (Nat.not_le_of_lt hp.2) (Nat.le_trans lo low))

theorem room (c : MkdirCall 1 rs m x) (mt : Matches x y) (facts : Facts y.ram)
    (post : Resolve.Installer.Parent y 0x123fe00 0x204628 3 z) : Room 1 rs z := by
  have out : Facts z.ram := by
    apply facts.frame
    apply post.1.frame.mono
    intro p hp
    unfold Metadata at hp
    unfold Resolve.outside Resolve.scratchSafe Resolve.OutsideCopy
    rw [mt.regs,c.path,c.name,c.dir,c.ino]
    unfold Window
    simp only [BitVec.reduceToNat]
    omega
  have a : Facts (parentRam z.ram 3) := out.save _ _ (by decide) (by decide)
  have b : Facts (uidRam 1 (parentRam z.ram 3)) := a.save _ _ (by decide) (by decide)
  have u : Facts (modeRam (uidRam 1 (parentRam z.ram 3)) rs[2]) := b.save _ _ (by decide) (by decide)
  refine ⟨3,?_,by decide,?_,?_,?_,4,by decide,by decide,u.free⟩
  · have word := post.2.2
    rw [mt.regs,c.dir] at word
    exact word
  · rw [a.names.workLinks]
    decide
  · simp only [deniedBits,a.workMode,a.uid,b.workUid]
    decide
  · rw [nextInode,b.next]
    decide

end Kernel.Proofs.Direct.ProcessSetup
