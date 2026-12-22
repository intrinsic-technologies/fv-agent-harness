import Kernel.Proofs.ProcessOutRenameResolveWalk
import Kernel.Proofs.FamilyVmRenamePlan
import Kernel.Proofs.ProcessFilesPermissions
import Kernel.Proofs.UserCopyReplay

namespace Kernel.Proofs.Direct.ProcessOutside.RenameChecks
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Direct.ProcessRun (Regs)
open Direct.FsRun (RuntimeTables)
open SlotModel.FsRun.Rename
open SlotModel.FsRun.Paths (PathResultF)
open Registry.PC
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def guarded (P : Addr → Prop) (p : Addr) : Prop :=
  NetRun.DenialVisit.Widen P p ∨ FsRun.Metadata p

copy_replay Kernel.Proofs.OutRenameReplay [
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen =>
    Kernel.Proofs.Direct.ProcessOutside.RenameChecks.guarded,
  Kernel.Proofs.Registry.PC.PhysicalJournal.above =>
    Kernel.Proofs.Direct.ProcessOutside.ResolveWalk.above
] in
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.renameEnter
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.OldResolved.next
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.newTest
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Live.exit
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Live.invalid
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Live.succeed
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.rootStage
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Child.children
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.walk
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.walkStart
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.selfTest
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.oldKind
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.absentTest
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.oldDir
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.oldDirAgain
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.newDir
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.newFile
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.targetDir
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.missing
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.root
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.nameOld
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.nameNew
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.oldAccess
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.oldCheck
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.newAccess
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.newCheck
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.newLink
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.sameTest
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Writing.probe
  Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Writing.limit

structure Move (rs : Regs) (m : Ram) (x : View) (o d : Nat) : Prop where
  live : Live rs m x
  lo : 4 ≤ o
  hi : o < 256
  parent : 3 ≤ d ∧ d < 256
  source : x.regs[15] = BitVec.ofNat 64 (8296*o)
  dest : x.regs[14] = (BitVec.ofNat 32 d).setWidth 64

inductive Stop (rs : Regs) (m : Ram) (x : View) : Prop where
  | returned : PathResultF rs m x → Stop rs m x
  | move {o d} : Move rs m x o d → x.pc = 0x204cd7 → Stop rs m x
  | release {o d t} {w : InitialWorld} : Move rs m x o d → x.pc = 0x204cc4 →
      4 ≤ t → t < 256 → RuntimeTables w x.ram →
      x.regs[12] = BitVec.ofNat 64 (8296*t) →
      x.regs[3] = (BitVec.ofNat 32 t).setWidth 64 → Stop rs m x

variable {w : InitialWorld} {rs : Regs} {m n : Ram} {x : View} {o t d : Nat}

theorem beforeMove (n : Ram) (lo : 4 ≤ o) (ho : o < 256) (hd : 3 ≤ d ∧ d < 256) :
    ∃ cost, ∀ x, Live rs m x → x.ram = n → x.pc = 0x204cd7 →
      x.regs[15] = BitVec.ofNat 64 (8296*o) → x.regs[14] = (BitVec.ofNat 32 d).setWidth 64 →
      ResolveWalk.Cert cost x (Stop rs m) :=
  ⟨0,fun _ live _ pc src dst => .done (.move ⟨live,lo,ho,hd,src,dst⟩ pc)⟩

theorem beforePut (n : Ram) (lo : 4 ≤ t) (ht : t < 256) (lo' : 4 ≤ o) (ho : o < 256)
    (hd : 3 ≤ d ∧ d < 256) (rt : RuntimeTables w n) :
    ∃ cost, ∀ x, Live rs m x → x.ram = n → x.pc = 0x204cc4 →
      x.regs[12] = BitVec.ofNat 64 (8296*t) → x.regs[3] = (BitVec.ofNat 32 t).setWidth 64 →
      x.regs[15] = BitVec.ofNat 64 (8296*o) → x.regs[14] = (BitVec.ofNat 32 d).setWidth 64 →
      ResolveWalk.Cert cost x (Stop rs m) :=
  ⟨0,fun _ live ram pc addr idx src dst => .done
    (.release ⟨live,lo',ho,hd,src,dst⟩ pc lo ht (ram.symm ▸ rt) addr idx)⟩

end Kernel.Proofs.Direct.ProcessOutside.RenameChecks
