import Kernel.Proofs.ProcessOutExecMeta
import Kernel.Proofs.ProcessFilesOther
import Kernel.Proofs.FamilyVmPhysMapSteps

namespace Kernel.Proofs.Direct.ProcessOutside.Exec.Page
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Registry.PC
open Direct.SlotMap Direct.UserMap
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def kept (p : Addr) := MapJournal.kept p ∨ Direct.FsRun.Metadata p
abbrev Cert := ProcessFiles.Ordinary.OtherCert kept

private theorem store {a : Addr} {n : Nat} {v : BitVec n}
    (old : Avoids MapJournal.kept (Write.store a v).journal)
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

theorem stackAvoid {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 2^30) :
    Avoids kept (Write.store a v).journal :=
  store (MapJournal.stackAvoid lo hi) (by omega) (.inr (by omega))

theorem mapCountAvoid (s : Fin 16) {v : BitVec 64} :
    Avoids kept (Write.store (countAddr s) v).journal := by
  have c := count_nat s
  have hs := s.isLt
  exact store (MapJournal.mapCountAvoid s) (by omega) (.inl (by omega))

theorem countAvoidAny (s : Fin 16) (v : Addr) :
    Avoids kept (Write.store (countAddr s) v).journal := mapCountAvoid s

theorem cellAvoid (s : Fin 16) {p : Nat} (hp : p < 67) (j : Fin 512) {n : Nat} {v : BitVec n}
    (hn : n ≤ 64) : Avoids kept (Write.store (SlotMap.cell s p j) v).journal := by
  have g := SlotMap.cell_geometry s hp j
  have b := (show ∀ i : Fin 16, 0x1a00000 ≤ (c6iMetalLayout.slotPml4 i).toNat from by decide) s
  have hn8 : n/8 ≤ 8 := by omega
  exact store (MapJournal.cellAvoid s hp j hn) (by omega) (.inr (by omega))

private theorem offReturn {q : Addr} {bs : List UInt8} (enc : Direct.Encoded q bs)
    (bad : ¬ Direct.Encoded 0x200cae bs) : q ≠ 0x200cae :=
  fun eq => bad (eq ▸ enc)

theorem _root_.Kernel.Proofs.ProcessOutExecMapReplay.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserCopy.popBX {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    ProcessFiles.Ordinary.OtherSite pc (Direct.Form.pop 0x5b) :=
  ⟨Journal.Checked.SlotModel.UserCopy.popBX h,
    (MapJournal.Checked.SlotModel.UserCopy.popBX h).2,offReturn h.popBX (by decide +kernel)⟩

theorem _root_.Kernel.Proofs.ProcessOutExecMapReplay.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserCopy.pop12 {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    ProcessFiles.Ordinary.OtherSite (pc + 1) (Direct.Form.popX 0x41 0x5c) :=
  ⟨Journal.Checked.SlotModel.UserCopy.pop12 h,
    (MapJournal.Checked.SlotModel.UserCopy.pop12 h).2,offReturn h.pop12 (by decide +kernel)⟩

theorem _root_.Kernel.Proofs.ProcessOutExecMapReplay.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserCopy.pop13 {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    ProcessFiles.Ordinary.OtherSite (pc + 3) (Direct.Form.popX 0x41 0x5d) :=
  ⟨Journal.Checked.SlotModel.UserCopy.pop13 h,
    (MapJournal.Checked.SlotModel.UserCopy.pop13 h).2,offReturn h.pop13 (by decide +kernel)⟩

theorem _root_.Kernel.Proofs.ProcessOutExecMapReplay.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserCopy.pop14 {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    ProcessFiles.Ordinary.OtherSite (pc + 5) (Direct.Form.popX 0x41 0x5e) :=
  ⟨Journal.Checked.SlotModel.UserCopy.pop14 h,
    (MapJournal.Checked.SlotModel.UserCopy.pop14 h).2,offReturn h.pop14 (by decide +kernel)⟩

theorem _root_.Kernel.Proofs.ProcessOutExecMapReplay.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserCopy.pop15 {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    ProcessFiles.Ordinary.OtherSite (pc + 7) (Direct.Form.popX 0x41 0x5f) :=
  ⟨Journal.Checked.SlotModel.UserCopy.pop15 h,
    (MapJournal.Checked.SlotModel.UserCopy.pop15 h).2,offReturn h.pop15 (by decide +kernel)⟩

theorem _root_.Kernel.Proofs.ProcessOutExecMapReplay.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserCopy.popBP {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    ProcessFiles.Ordinary.OtherSite (pc + 9) (Direct.Form.pop 0x5d) :=
  ⟨Journal.Checked.SlotModel.UserCopy.popBP h,
    (MapJournal.Checked.SlotModel.UserCopy.popBP h).2,offReturn h.popBP (by decide +kernel)⟩

theorem _root_.Kernel.Proofs.ProcessOutExecMapReplay.Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserCopy.returnSite {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    ProcessFiles.Ordinary.OtherSite (pc + 10) (Direct.Form.ret) :=
  ⟨Journal.Checked.SlotModel.UserCopy.returnSite h,
    (MapJournal.Checked.SlotModel.UserCopy.returnSite h).2,offReturn h.returnSite (by decide +kernel)⟩

end Kernel.Proofs.Direct.ProcessOutside.Exec.Page

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

copy_replay Kernel.Proofs.ProcessOutExecMapReplay [
  Kernel.Proofs.Registry.PC.Avoid.OtherSite => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Registry.PC.Avoid.markOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.markOther,
  Kernel.Proofs.Registry.PC.Avoid.OtherCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherCert,
  Kernel.Proofs.Registry.PC.MapJournal.kept => Kernel.Proofs.Direct.ProcessOutside.Exec.Page.kept,
  Kernel.Proofs.Registry.PC.MapJournal.Cert => Kernel.Proofs.Direct.ProcessOutside.Exec.Page.Cert,
  Kernel.Proofs.Registry.PC.MapJournal.stackAvoid => Kernel.Proofs.Direct.ProcessOutside.Exec.Page.stackAvoid,
  Kernel.Proofs.Registry.PC.MapJournal.mapCountAvoid => Kernel.Proofs.Direct.ProcessOutside.Exec.Page.mapCountAvoid,
  Kernel.Proofs.Registry.PC.MapJournal.countAvoidAny => Kernel.Proofs.Direct.ProcessOutside.Exec.Page.countAvoidAny,
  Kernel.Proofs.Registry.PC.MapJournal.cellAvoid => Kernel.Proofs.Direct.ProcessOutside.Exec.Page.cellAvoid
] in
  Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserMap.page_to_branch
  Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserMap.prepare_zero
  Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserMap.install_page
  Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserMap.map_existing
  Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.UserMap.after_zero
  Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.HighCopy.zero_tail
  Kernel.Proofs.Registry.PC.MapJournal.Checked.SlotModel.HighCopy.zero_restore
  Kernel.Proofs.Registry.PC.MapJournal.startZero
  Kernel.Proofs.Registry.PC.MapJournal.smallCallZero
