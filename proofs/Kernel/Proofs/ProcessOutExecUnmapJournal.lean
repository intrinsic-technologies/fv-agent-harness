import Kernel.Proofs.ProcessOutExecMeta
import Kernel.Proofs.ProcessFilesOther
import Kernel.Proofs.ProcessFilesClosePhysical

namespace Kernel.Proofs.Direct.ProcessOutside.Exec.Unmap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Kernel.Proofs.Registry.PC
open Direct.SlotMap Direct.UserMap
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def kept (p : Addr) := UnmapJournal.kept p ∨ Direct.FsRun.Metadata p
abbrev Cert := ProcessFiles.Ordinary.OtherCert kept

theorem stable [Kernel.Proofs.NetworkConfig] {w : InitialWorld} (hw : valid w) (p : Addr) (hp : kept p) :
    Resume.StableByte w p := by
  rcases hp with h | h
  · exact SlotModel.Trap.Inputs.stable hw h.input
  · exact Direct.Inputs.stable hw (Direct.PrepCopy.Pipe.metaInput h)

private theorem store {a : Addr} {n : Nat} {v : BitVec n}
    (old : Avoids UnmapJournal.kept (Write.store a v).journal)
    (hi : a.toNat + n/8 ≤ 2^64)
    (sep : (0x20d008 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x222ae0) ∨ 0x629300 ≤ a.toNat) :
    Avoids kept (Write.store a v).journal := by
  have avoidsMetadata : Avoids Direct.FsRun.Metadata (Write.store a v).journal := by
    refine .store old.1 ?_ hi
    intro p hp hit
    unfold Window at hp
    unfold Direct.FsRun.Metadata Window at hit
    omega
  exact ⟨old.1,fun p b mem h => h.elim (old.2 p b mem) (avoidsMetadata.2 p b mem)⟩

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal :=
  store (UnmapJournal.above lo hi) (by omega) (.inr (by omega))

theorem leafAvoid (s : Fin 16) {i : Nat} (hi : i < 32768) :
    Avoids kept (Write.store (table s 3 + BitVec.ofNat 64 (8*i)) 0#64).journal := by
  have lo := (SlotInit.bounds s 3 (by decide)).1
  have up := (SlotModel.UserMap.leaves_workspace s).1
  have pos := addr_sum (table s 3) (8*i) (by omega)
  exact store (UnmapJournal.leafAvoid s hi) (by omega) (.inr (by omega))

theorem countAvoid (s : Fin 16) : Avoids kept (Write.store (countAddr s) 0#64).journal := by
  have := count_nat s
  exact store (UnmapJournal.countAvoid s) (by omega) (.inl (by omega))

theorem exitWord {a : Addr} (ha : SlotModel.FaultDispatch.ExitStack a) (v : Addr) :
    Avoids kept (Write.store (a-8) v).journal := by
  have := ha.lo
  have := ha.hi
  have := ha.word
  exact above (by omega) (by omega)

theorem ownerWord (v : BitVec 32) : Avoids kept (Write.store 0x20d1f8 v).journal :=
  store (UnmapJournal.ownerWord v) (by decide) (.inl (by decide))

end Kernel.Proofs.Direct.ProcessOutside.Exec.Unmap

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

copy_replay Kernel.Proofs.ProcessOutExecUnmap [
  Kernel.Proofs.Registry.PC.Avoid.OtherSite => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Registry.PC.Avoid.markOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.markOther,
  Kernel.Proofs.Registry.PC.Avoid.OtherCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherCert,
  Kernel.Proofs.Registry.PC.UnmapJournal.kept => Kernel.Proofs.Direct.ProcessOutside.Exec.Unmap.kept,
  Kernel.Proofs.Registry.PC.UnmapJournal.Cert => Kernel.Proofs.Direct.ProcessOutside.Exec.Unmap.Cert,
  Kernel.Proofs.Registry.PC.UnmapJournal.above => Kernel.Proofs.Direct.ProcessOutside.Exec.Unmap.above,
  Kernel.Proofs.Registry.PC.UnmapJournal.leafAvoid => Kernel.Proofs.Direct.ProcessOutside.Exec.Unmap.leafAvoid,
  Kernel.Proofs.Registry.PC.UnmapJournal.countAvoid => Kernel.Proofs.Direct.ProcessOutside.Exec.Unmap.countAvoid,
  Kernel.Proofs.Registry.PC.UnmapJournal.exitWord => Kernel.Proofs.Direct.ProcessOutside.Exec.Unmap.exitWord,
  Kernel.Proofs.Registry.PC.UnmapJournal.ownerWord => Kernel.Proofs.Direct.ProcessOutside.Exec.Unmap.ownerWord
] in
  Kernel.Proofs.Registry.PC.UnmapJournal.Checked.SlotModel.UserMap.user_unmap_all
  Kernel.Proofs.Registry.PC.UnmapJournal.Checked.SlotModel.FaultDispatch.exit_call
  Kernel.Proofs.Registry.PC.UnmapJournal.Checked.SlotModel.FaultDispatch.exit_test
  Kernel.Proofs.Registry.PC.UnmapJournal.Checked.SlotModel.FaultDispatch.exit_root
  Kernel.Proofs.Registry.PC.UnmapJournal.Checked.Schedule.ret_block
