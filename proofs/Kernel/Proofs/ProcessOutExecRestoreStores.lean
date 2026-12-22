import Kernel.Proofs.ProcessOutExecLeaf

namespace Kernel.Proofs.Direct.ProcessOutside.Exec.Leaf
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Registry.PC
open Direct.LoaderBoundary (Avoids)
open Direct.RoleLoader (proc proc_nat)
open SlotModel.ProcessRun.Family
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

private theorem middle {a : Addr} {n : Nat} {v : BitVec n}
    (old : Avoids (NetRun.DenialVisit.Widen Journal.kept) (Write.store a v).journal)
    (lo : 0x20d008 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x222ae0) :
    Avoids kept (Write.store a v).journal := by
  have avoidsMetadata : Avoids Direct.FsRun.Metadata (Write.store a v).journal := by
    refine .store old.1 ?_ (by omega)
    intro p hp hit
    unfold Window at hp
    unfold Direct.FsRun.Metadata Window at hit
    omega
  exact ⟨old.1,fun p b mem h => h.elim (old.2 p b mem) (avoidsMetadata.2 p b mem)⟩

theorem vector {p : Addr} (h : ExecVectorCell p) (v : Addr) :
    Avoids kept (Write.store p v).journal := by
  have := h.1
  have := h.2
  exact middle (h.avoid v) (by omega) (by omega)

theorem process {width : Nat} (i : Fin 16) (off : Nat) (v : BitVec width)
    (safe : off + width/8 ≤ 688 ∨ 716 ≤ off ∧ off + width/8 ≤ 760) :
    Avoids kept (Write.store (proc i + bump off) v).journal := by
  have base := proc_nat i
  have pos : (proc i + bump off).toNat = (proc i).toNat + off := addr_sum _ off (by omega)
  exact middle (execProcessAvoid i off v safe) (by omega) (by omega)

theorem owner :
    Avoids kept (Write.store 0x20d1f8 0xffffffff#32).journal :=
  middle execOwnerAvoid (by decide) (by decide)

end Kernel.Proofs.Direct.ProcessOutside.Exec.Leaf

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

copy_replay Kernel.Proofs.ProcessOutExecLeaves [
  Kernel.Proofs.Registry.PC.Avoid.OtherSite => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Registry.PC.Avoid.markOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.markOther,
  Kernel.Proofs.Registry.PC.Avoid.OtherCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherCert,
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen => Kernel.Proofs.Direct.ProcessOutside.Exec.Leaf.Widen,
  Kernel.Proofs.Registry.PC.PhysicalJournal.above => Kernel.Proofs.Direct.ProcessOutside.Exec.Leaf.above,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ExecVectorCell.avoid =>
    Kernel.Proofs.Direct.ProcessOutside.Exec.Leaf.vector,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execProcessAvoid =>
    Kernel.Proofs.Direct.ProcessOutside.Exec.Leaf.process,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execOwnerAvoid =>
    Kernel.Proofs.Direct.ProcessOutside.Exec.Leaf.owner
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execStringCall
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execStringBack
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execVectorCallP
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execVectorBack
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execResetCall
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execResetStores
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execModeIndex
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execOwnerCall
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.execBreakStores
