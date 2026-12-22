import Kernel.Proofs.FamilyPathsRemoveEnter
import Kernel.Proofs.FamilyPathsReturn
import Kernel.Proofs.FamilyPathsResolveLinkedPlan
import Kernel.Proofs.FamilyFilesResolveEntry

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs entryAddr)
open Kernel.Proofs.KernelObjects.Ramfs (inoParent)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {q : Kind} {i : Fin 16} {rs : Regs} {m n : Ram} {x y z : View}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState} {k : Nat}

structure Exit (rs : Regs) (m : Ram) : Prop where
  saved : memLoad m 0x123ff08#64 64 = rs[3]
  ret : memLoad m 0x123ff18#64 64 = 0x200cae

theorem Exit.frame (h : Exit rs m) (f : Frame (Window 0x123ff08 24) m n) :
    Exit rs n := by
  refine ⟨(f.load (n := 64) ?_).trans h.saved,(f.load (n := 64) ?_).trans h.ret⟩
  all_goals
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    exact ⟨by omega,by omega⟩

def dirWord (m : Ram) := memLoad m 0x123ff00#64 32
def inoWord (m : Ram) := memLoad m 0x123ff04#64 32

structure Found (m : Ram) : Prop where
  dir : (dirWord m).toNat < 256
  ino : (inoWord m).toNat < 256 ∨ inoWord m = 0xffffffff
  parent : inoWord m ≠ 0xffffffff →
    inoParent m (inoWord m).toNat = dirWord m

structure Resolved (q : Kind) (i : Fin 16) (rs : Regs) (m : Ram) (z : View) : Prop where
  pc : z.pc = q.pc 42
  sp : z.regs[4] = 0x123ff00
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = entryAddr i
  stride : z.regs[15] = rs[15]
  exit : Exit rs z.ram
  nonblocking : z.regs[0] ≠ 0x4000000000000000
  effect : PathEffect m z.ram
  success : z.regs[0] = 0 → Found z.ram

theorem Call.resolved (c : Call q i rs m x) (mt : Matches x y)
    (word : memLoad m 0x123ff18 64 = 0x200cae)
    (post : Resolve.Linked.Post y 0x123fe40 (q.pc 42) z) : Resolved q i rs m z := by
  have preserved : Frame (fun p => Inputs p ∧ 0x123ff08 ≤ p.toNat) x.ram z.ram := by
    refine (mt.mem.mono fun _ h => h.1).trans (post.frame.mono ?_)
    intro p hp
    unfold Resolve.outside Resolve.scratchSafe Resolve.OutsideCopy
    rw [mt.regs,c.path,c.name,c.dir,c.ino]
    unfold Window
    simp only [BitVec.reduceToNat]
    omega
  have fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m z.ram := by
    refine (c.frame.mono ?_).trans ((mt.mem.mono fun _ h => h.1).trans (post.frame.mono ?_))
    · intro p hp
      have outside := hp.2
      unfold pathScratch Window at outside
      unfold Window
      omega
    · intro p hp
      have outside := hp.2
      unfold pathScratch Window at outside
      unfold Resolve.outside Resolve.scratchSafe Resolve.OutsideCopy
      rw [mt.regs,c.path,c.name,c.dir,c.ino]
      unfold Window
      simp only [BitVec.reduceToNat]
      omega
  have saved : Exit rs x.ram := by
    refine ⟨c.saved,(c.frame.load (n := 64) ?_).trans word⟩
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    unfold Window
    omega
  refine ⟨post.pc,post.sp,by rw [post.bp,mt.regs,c.bp],by rw [post.bx,mt.regs,c.bx],
    by rw [post.r15,mt.regs,c.stride],saved.frame (preserved.mono ?_),
    post.nonblocking,.scratch fr,?_⟩
  · intro p hp
    unfold Window at hp
    exact ⟨Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),hp.1⟩
  · intro ok
    obtain ⟨⟨dir,ino,_⟩,par⟩ := post.success ok
    rw [mt.regs,c.dir] at dir
    rw [mt.regs,c.ino] at ino
    rw [mt.regs,c.ino,c.dir] at par
    exact ⟨dir,ino,par⟩

theorem Call.scratch (h : Call q i rs m x) (mt : Matches x y) :
    Frame (fun p => Inputs p ∧ ¬ FamilyFiles.Scratch p) m y.ram := by
  refine (h.frame.mono ?_).trans (mt.mem.mono fun _ hp => hp.1)
  intro p hp hit
  apply hp.2
  left
  unfold Window at hit ⊢
  omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
