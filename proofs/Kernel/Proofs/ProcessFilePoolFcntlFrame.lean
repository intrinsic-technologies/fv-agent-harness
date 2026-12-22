import Kernel.Proofs.ProcessFilePoolDupStores
import Kernel.Proofs.ProcessOutsideFcntlStores

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Pool
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Avoid (OtherSite markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.ProcessFilePool (Tracked IncludeHeaders Headers Slots ReleaseStep)
open Kernel.Proofs.Direct.ProcessOutside
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History (ProtectedByte)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 950000
set_option pp.structureInstances false

def Region (P : Addr → Prop) := IncludeHeaders (Flags.Region P)
abbrev Trail := Tracked (Flags.Region ProtectedByte) OtherSite

structure Read (pc : Addr) (op : Form) : Prop where
  site : OtherSite pc op
  quiet : ∀ (x : View) sample, Avoids (Region ProtectedByte) (op.eval x sample).write.journal

theorem avoidPush {s : Addr} (area : Inside Workspace s 64) (low : 0x1220000 ≤ s.toNat)
    (a : Addr) (part : s.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ s.toNat + 64) (v : Addr) :
    Avoids (Region ProtectedByte) (Write.store a v).journal := by
  have := area.1
  apply IncludeHeaders.store (Flags.avoidPush area low a part v) (by omega)
  rintro p win (slot | row)
  · unfold Slots Window at slot
    unfold Window at win
    omega
  unfold Window at win
  omega

theorem read {x : View} {n : Nat} {Q : View → Prop}
    (h : AvoidCert (Region ProtectedByte) OtherSite n x Q) : Trail n x Q :=
  Tracked.withHeaders h

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Pool

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
copy_replay Kernel.Proofs.FilePoolFlags [
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Pool.Region,
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.Read =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Pool.Read,
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.Read.mk =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Pool.Read.mk,
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.Read.site =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Pool.Read.site,
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.Read.quiet =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Pool.Read.quiet,
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.avoidPush =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.Pool.avoidPush
] in
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.lookup
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.route
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.getRun
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.reply
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.load
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.checkFree
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.restore
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.save
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.fcntlRun
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.AtRet.finish
