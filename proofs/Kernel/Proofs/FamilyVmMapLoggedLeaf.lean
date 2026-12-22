import Kernel.Proofs.AssemblyLeafMap
import Kernel.Proofs.FamilyVmMapLoggedHugeStores
import Kernel.Proofs.FamilyVmMapLoggedZero
import Kernel.Proofs.FamilyVmMapLoggedHuge

namespace Kernel.Proofs.Registry.PC.MapJournal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct Direct.NetRun.DenialVisit
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem extra_bounds {p : Addr} (h : PassiveBytes p ∨ Window 0x20c3c0 24 p) :
    (0x20c3c0 ≤ p.toNat ∧ p.toNat < 0x20c3d8) ∨ (0x20d1f0 ≤ p.toNat ∧ p.toNat < 0x20d208) ∨
    (∃ i : Fin 16, 0x20d210 + 912 * i.val + 688 ≤ p.toNat ∧
      p.toNat < 0x20d210 + 912 * i.val + 716) ∨
    (0x629968 ≤ p.toNat ∧ p.toNat < 0x629978) ∨ (0x62a988 ≤ p.toNat ∧ p.toNat < 0x62a998) ∨
    (0x62a9e0 ≤ p.toNat ∧ p.toNat < 0x62a9e2) := by
  rcases h with (((u|⟨i,r⟩)|pid|(c|d)|budget|admin)|f)
  · unfold Window at u; right; left; omega
  · unfold Window at r; right; right; left; exact ⟨i,by omega,by omega⟩
  · unfold Window at pid; right; left; omega
  · unfold Window at c; right; left; omega
  · unfold Window at d; right; right; right; left; omega
  · unfold NetRun.BudgetBytes Window at budget; right; right; right; right; left; omega
  · unfold Window at admin; right; right; right; right; right; omega
  · unfold Window at f; left; omega

theorem widen_of {a : Addr} {n : Nat} {v : BitVec n}
    (old : Avoids Journal.kept (Write.store a v).journal) (bound : a.toNat + n/8 ≤ 2^64)
    (miss : ∀ p, Window a.toNat (n/8) p → ¬ (PassiveBytes p ∨ Window 0x20c3c0 24 p)) :
    Avoids kept (Write.store a v).journal := by
  have extra : Avoids (fun p => PassiveBytes p ∨ Window 0x20c3c0 24 p) (Write.store a v).journal :=
    .store old.1 miss (by omega)
  refine ⟨old.1,?_⟩
  rintro p b mem ((h|h)|h)
  · exact old.2 p b mem h
  · exact extra.2 p b mem (.inl h)
  · exact extra.2 p b mem (.inr h)

theorem mapCountAvoid (s : Fin 16) {v : BitVec 64} :
    Avoids kept (Write.store (Direct.UserMap.countAddr s) v).journal := by
  have c := Direct.UserMap.count_nat s
  have hs := s.isLt
  refine widen_of (Journal.mapCountAvoid s) (by omega) fun p hp hit => ?_
  unfold Window at hp
  rw [c] at hp
  rcases extra_bounds hit with h|h|⟨i,h⟩|h|h|h
  all_goals (try have := i.isLt)
  all_goals omega

theorem countAvoidAny (s : Fin 16) (v : Addr) :
    Avoids kept (Write.store (Direct.UserMap.countAddr s) v).journal := by
  have c := Direct.UserMap.count_nat s
  have hs := s.isLt
  refine widen_of (Journal.countAvoidAny s v) (by omega) fun p hp hit => ?_
  unfold Window at hp
  rw [c] at hp
  rcases extra_bounds hit with h|h|⟨i,h⟩|h|h|h
  all_goals (try have := i.isLt)
  all_goals omega

theorem cellAvoid (s : Fin 16) {p : Nat} (hp : p < 67) (j : Fin 512) {n : Nat} {v : BitVec n}
    (hn : n ≤ 64) : Avoids kept (Write.store (SlotMap.cell s p j) v).journal := by
  have g := SlotMap.cell_geometry s hp j
  have b := (show ∀ i : Fin 16, 0x1a00000 ≤ (c6iMetalLayout.slotPml4 i).toNat from by decide) s
  have hn8 : n/8 ≤ 8 := by omega
  refine widen_of (Journal.cellAvoid s hp j hn) (by omega) fun q hq hit => ?_
  unfold Window at hq
  rcases extra_bounds hit with h|h|⟨i,h⟩|h|h|h
  all_goals (try have := i.isLt)
  all_goals omega

leaf_journal_in Kernel.Proofs.Registry.PC.MapJournal SlotModel.UserMap.prepare_zero
leaf_journal_in Kernel.Proofs.Registry.PC.MapJournal SlotModel.UserMap.install_page
leaf_journal_in Kernel.Proofs.Registry.PC.MapJournal SlotModel.UserMap.map_existing
leaf_journal_in Kernel.Proofs.Registry.PC.MapJournal SlotModel.UserMap.after_zero
leaf_journal_in Kernel.Proofs.Registry.PC.MapJournal SlotModel.HighCopy.zero_tail
leaf_journal_in Kernel.Proofs.Registry.PC.MapJournal SlotModel.HighCopy.zero_restore

theorem offCopy {q : Addr} {bs : List UInt8} (enc : Direct.Encoded q bs)
    (bad : ¬ Direct.Encoded FsRun.lm.rxCopyEntryPc bs) : q ≠ FsRun.lm.rxCopyEntryPc :=
  fun eq => bad (eq ▸ enc)

theorem Checked.SlotModel.UserCopy.popBX {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    Avoid.OtherSite pc (Direct.Form.pop 0x5b) :=
  ⟨Journal.Checked.SlotModel.UserCopy.popBX h,offCopy h.popBX (by decide +kernel)⟩

theorem Checked.SlotModel.UserCopy.pop12 {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    Avoid.OtherSite (pc + 1) (Direct.Form.popX 0x41 0x5c) :=
  ⟨Journal.Checked.SlotModel.UserCopy.pop12 h,offCopy h.pop12 (by decide +kernel)⟩

theorem Checked.SlotModel.UserCopy.pop13 {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    Avoid.OtherSite (pc + 3) (Direct.Form.popX 0x41 0x5d) :=
  ⟨Journal.Checked.SlotModel.UserCopy.pop13 h,offCopy h.pop13 (by decide +kernel)⟩

theorem Checked.SlotModel.UserCopy.pop14 {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    Avoid.OtherSite (pc + 5) (Direct.Form.popX 0x41 0x5e) :=
  ⟨Journal.Checked.SlotModel.UserCopy.pop14 h,offCopy h.pop14 (by decide +kernel)⟩

theorem Checked.SlotModel.UserCopy.pop15 {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    Avoid.OtherSite (pc + 7) (Direct.Form.popX 0x41 0x5f) :=
  ⟨Journal.Checked.SlotModel.UserCopy.pop15 h,offCopy h.pop15 (by decide +kernel)⟩

theorem Checked.SlotModel.UserCopy.popBP {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    Avoid.OtherSite (pc + 9) (Direct.Form.pop 0x5d) :=
  ⟨Journal.Checked.SlotModel.UserCopy.popBP h,offCopy h.popBP (by decide +kernel)⟩

theorem Checked.SlotModel.UserCopy.returnSite {pc : Addr} (h : Direct.UserCopy.PopSites pc) :
    Avoid.OtherSite (pc + 10) (Direct.Form.ret) :=
  ⟨Journal.Checked.SlotModel.UserCopy.returnSite h,offCopy h.returnSite (by decide +kernel)⟩

leaf_journal_in Kernel.Proofs.Registry.PC.MapJournal SlotModel.UserImage.huge_lookup
leaf_journal_in Kernel.Proofs.Registry.PC.MapJournal SlotModel.UserImage.HugeTested.prepare
leaf_journal_in Kernel.Proofs.Registry.PC.MapJournal SlotModel.UserImage.HugeZeroCall.publish
leaf_journal_in Kernel.Proofs.Registry.PC.MapJournal SlotModel.UserImage.HugeTested.hit_exact
leaf_journal_in Kernel.Proofs.Registry.PC.MapJournal SlotModel.HighCopy.huge_args
leaf_journal_in Kernel.Proofs.Registry.PC.MapJournal SlotModel.HighCopy.huge_tail

end Kernel.Proofs.Registry.PC.MapJournal
