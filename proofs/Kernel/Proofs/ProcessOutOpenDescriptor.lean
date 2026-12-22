import Kernel.Proofs.ProcessOutOpenHead

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.Ramfs
open Direct.LoaderBoundary (AvoidCert Avoids)
open Registry.PC.Avoid (markOther)
open Registry.PC.Mx (unchanged)
open NetRun.DenialVisit (Widen LeafCert)
open SlotModel.FsRun SlotModel.FsRun.Open
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
local notation "lm" => KernelLinkMap.pinned

theorem fileWrite {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x211d60 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x212960) :
    Avoids (Widen Release) (Write.store a v).journal := by
  refine guardStore (Ofile.Lift.fileWrite lo hi) (by omega) ?_
  intro q win guard
  have := guard.bounds
  unfold Window at win
  omega

theorem fdWrite (p : Fin 16) (d : Fin 32) {n : Nat} {v : BitVec n} (off : Nat)
    (fit : off + n/8 ≤ 4) :
    Avoids (Widen Release) (Write.store (fdAddr lm p d + BitVec.ofNat 64 off) v).journal := by
  have base := Direct.FsRecovery.descriptor_nat p d
  have hp := p.isLt
  have hd := d.isLt
  have ea : (fdAddr lm p d + BitVec.ofNat 64 off).toNat =
      0x20d210 + 912*p.val + 776 + 4*d.val + off := by
    rw [BitVec.toNat_add,base,BitVec.toNat_ofNat]
    omega
  refine guardStore (Publish.Lift.fdWrite p d off fit) (by omega) ?_
  intro q win guard
  have := guard.bounds
  unfold Window at win
  omega

theorem fdWrite0 (p : Fin 16) (d : Fin 32) {n : Nat} {v : BitVec n} (fit : n/8 ≤ 4) :
    Avoids (Widen Release) (Write.store (fdAddr lm p d) v).journal := by
  have base := Direct.FsRecovery.descriptor_nat p d
  have hp := p.isLt
  have hd := d.isLt
  refine guardStore (Publish.Lift.fdWrite0 p d fit) (by omega) ?_
  intro q win guard
  have := guard.bounds
  unfold Window at win
  omega

open Kernel.Proofs.KernelObjects.FdPipe ForkTables OpenArgs
open SlotModel.FsRun.Open.Ofile
theorem inc {x : View} {i : Nat} (hi : i < 256) (pc : x.pc = 0x2021ab)
    (refAddr : x.regs[8] = inodeAddr i + 32) :
    LeafCert Release 3 x (fun y => y.pc = 0x2021c0 ∧ y.regs = Vector.set x.regs 0 x.regs[10] ∧
      y.ram = addRef x.ram i) := by
  have bounds := inodeAddr_bounds hi
  have pos : (inodeAddr i + 32).toNat = (inodeAddr i).toNat + 32 :=
    fieldAddr_toNat hi (c := 32) (by decide)
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip2021ab rfl unchanged rfl) with [incMem32X,refAddr]
  · exact (SlotModel.FsRecovery.Inode.inode hi).sub 32 4 (by decide)
  · refine guardStore (a := inodeAddr i + 32)
      (Ofile.Lift.widenAvoid (Paths.inodeWrite (off := 32) hi (by decide)))
      (by omega) ?_
    intro q win
    apply Guard.apart hi (d := 32) (k := 4) (by decide) (.inl (by decide))
    unfold Window at win ⊢
    omega
  jstep (markOther _ _ ip2021ae rfl unchanged rfl) with []
  all_goals try exact trivial
  jstep (markOther _ _ ip2021b1 rfl unchanged rfl) with []
  all_goals try exact trivial
  exact .done ⟨rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

copy_replay Kernel.Proofs.OutOpenReplay [
  Kernel.Proofs.Registry.PC.PhysicalJournal.above => Kernel.Proofs.Direct.ProcessOutside.OpenVisit.above,
  Kernel.Proofs.Registry.PC.Journal.kept => Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Journal,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.ReleaseAll =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Release,
  Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.release_area =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.area,
  Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.widen_kept =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.widen,
  Kernel.Proofs.Direct.SlotModel.FsRun.Open.Ofile.Lift.fileWrite =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.fileWrite,
  Kernel.Proofs.Direct.SlotModel.FsRun.Open.Ofile.Lift.inc =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.inc,
  Kernel.Proofs.Direct.SlotModel.FsRun.Open.Publish.Lift.fdWrite =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.fdWrite,
  Kernel.Proofs.Direct.SlotModel.FsRun.Open.Publish.Lift.fdWrite0 =>
    Kernel.Proofs.Direct.ProcessOutside.OpenVisit.fdWrite0
] in
  Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode.Lift.allocate
  Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode.Lift.existingError
  Kernel.Proofs.Direct.SlotModel.FsRun.Open.Publish.Lift.complete
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.restore
