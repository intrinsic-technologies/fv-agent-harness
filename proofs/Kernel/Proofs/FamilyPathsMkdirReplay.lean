import Kernel.Proofs.FamilyPathsMkdirClear
import Kernel.Proofs.AssemblyLeafRule

namespace Kernel.Proofs.PathsReplay
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inoId)
open Kernel.Proofs.Direct.SlotModel.FsRun.Paths
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

abbrev Registry.PC.Journal.Cert := Kernel.Proofs.Registry.PC.PhysicalJournal.Cert
abbrev Registry.PC.Journal.above := @Kernel.Proofs.Registry.PC.PhysicalJournal.above

def Direct.SlotModel.FsRun.Paths.MkdirSlots (m : Ram) (i : Nat) : Prop :=
  (∃ cost j, i ≤ j ∧ j < 256 ∧ inoId m j = 0 ∧
    ∀ x, MkdirScan m i x → x.pc = 0x2046e0 →
      Kernel.Proofs.Registry.PC.PhysicalJournal.Cert cost x (fun y => y.pc = 0x2046f7 ∧ MkdirTested m j y)) ∨
  (∃ cost, ∀ x, MkdirScan m i x → x.pc = 0x2046e0 →
      Kernel.Proofs.Registry.PC.PhysicalJournal.Cert cost x (fun y => y.pc = 0x204796 ∧ y.regs[4] = 0x123fec0 ∧ y.ram = m))

leaf_replay Kernel.Proofs keeping Kernel.Proofs.Registry.PC.Journal.kept for
  Registry.PC.Journal.Cert.bind Registry.PC.Journal.Cert.weaken
  Direct.SlotModel.FsRun.Paths.jCheck
  Direct.SlotModel.FsRun.Paths.mkdirPush
  Direct.SlotModel.FsRun.Paths.mkdirArgs
  Direct.SlotModel.FsRun.Paths.callResolve
  Direct.SlotModel.FsRun.Paths.mkdirEnter
  Direct.SlotModel.FsRun.Paths.mkdirReturn
  Direct.SlotModel.FsRun.Paths.mkdirTest
  Direct.SlotModel.FsRun.Paths.mkdirExists
  Direct.SlotModel.FsRun.Paths.cmpRipZero
  Direct.SlotModel.FsRun.Paths.mkdirEmpty
  Direct.SlotModel.FsRun.Paths.MkdirResolved.tests
  Direct.SlotModel.FsRun.Paths.MkdirParent.link
  Direct.SlotModel.FsRun.Paths.mkdirNoParent
  Direct.SlotModel.FsRun.Paths.MkdirLink.access
  Direct.SlotModel.FsRun.Paths.MkdirAccess.check
  Direct.SlotModel.FsRun.Paths.cmpRipQword
  Direct.SlotModel.FsRun.Paths.mkdirLimit
  Direct.SlotModel.FsRun.Paths.mkdirFinish
  Direct.SlotModel.FsRun.Paths.mkdirFull
  Direct.SlotModel.FsRun.Paths.mkdirStart
  Direct.SlotModel.FsRun.Paths.MkdirScan.probe
  Direct.SlotModel.FsRun.Paths.mkdirAfterName
  Direct.SlotModel.FsRun.Paths.MkdirTested.occupied
  Direct.SlotModel.FsRun.Paths.MkdirScan.skip
  Direct.SlotModel.FsRun.Paths.mkdirSlots
  Direct.SlotModel.FsRun.Paths.MkdirTested.clearCall

end Kernel.Proofs.PathsReplay
