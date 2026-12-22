import Kernel.Proofs.ProcessOutMkdir
import Kernel.Proofs.ProcessFilesMkdirScan
import Kernel.Proofs.UserCopyReplay

namespace Kernel.Proofs.Direct.ProcessOutside.Mkdir
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open NetRun.DenialVisit LoaderBoundary Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def WithRecords (P : Addr → Prop) (p : Addr) : Prop :=
  Widen P p ∨ FsRun.Records p

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids (WithRecords Journal.kept) (Write.store a v).journal := by
  have old := PhysicalJournal.above (v := v) lo hi
  have records : Avoids FsRun.Records (Write.store a v).journal := by
    refine .store old.1 ?_ (by omega)
    intro p span h
    unfold FsRun.Records at h
    unfold Window at span
    omega
  exact ⟨old.1,fun p b mem h => h.elim (old.2 p b mem) (records.2 p b mem)⟩

end Kernel.Proofs.Direct.ProcessOutside.Mkdir

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
copy_replay Kernel.Proofs.OutMkdirScan [
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen => Kernel.Proofs.Direct.ProcessOutside.Mkdir.WithRecords,
  Kernel.Proofs.Registry.PC.PhysicalJournal.above => Kernel.Proofs.Direct.ProcessOutside.Mkdir.above
] in
  Kernel.Proofs.PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirEnter
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.Signed.route
  Kernel.Proofs.Direct.SlotModel.FsRun.Paths.MkdirNamed.returned
