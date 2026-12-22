import Kernel.Proofs.RegistryPCJournalRule
import Kernel.Proofs.UserMapRunPageTrack
import Kernel.Proofs.UserMapRunSlotPageSites
import Kernel.Proofs.UserMapRunSlotPage
import Kernel.Proofs.UserMapRunSlotUnmap
import Kernel.Proofs.UserMapRunSlotInc
import Kernel.Proofs.UserMapRunReset
import Kernel.Proofs.UserMapRunPageInstall

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Kernel.Proofs.Direct.LoaderBoundary (Avoids)
set_option autoImplicit false

theorem stackAvoid {a : Direct.Addr} {n : Nat} {v : BitVec n} (lo : 0x1220000 ≤ a.toNat)
    (hi : a.toNat + n/8 ≤ 2^30) : Avoids kept (Direct.Write.store a v).journal := by
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Direct.Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Direct.Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp hit
    unfold Direct.Window at hp
    rcases hit with role | files
    · have := role_below role
      omega
    · have := file_bounds files
      omega

theorem mapCountAvoid (s : Fin 16) {v : BitVec 64} :
    Avoids kept (Direct.Write.store (Direct.UserMap.countAddr s) v).journal := by
  have c := Direct.UserMap.count_nat s
  have hs := s.isLt
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Direct.Separate
    rw [c]
    simp only [BitVec.reduceToNat]
    omega
  · unfold Direct.Separate
    rw [c]
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp hit
    unfold Direct.Window at hp
    rw [c] at hp
    rcases hit with ⟨i,role⟩ | files
    · unfold Direct.Window at role
      have := i.isLt
      omega
    · rcases files with ⟨i,fw⟩ | big
      · unfold Direct.Window at fw
        have := i.isLt
        omega
      · omega

end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.UserMap
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

theorem save_map {s : Fin 16} {va sp ret : Addr} {x y : View} (h : MapCaller s va sp ret x)
    (a : MapChecked va x y) :
    Kernel.Proofs.Registry.PC.Journal.Cert 6 y (MapSaved (bottom sp) x) := by
  let b := bottom sp
  have stack : Inside Kernel.Proofs.Direct.SlotModel.Workspace b 64 :=
    Kernel.Proofs.Direct.SlotModel.UserMap.MapArgs.area h.toMapArgs
  have room := h.room
  have lo (k : Nat) (hk : k ≤ 56) : 0x1220000 ≤ (b + BitVec.ofNat 64 k).toNat := by
    simp only [b,bottom]
    bv_omega
  have pc : y.pc = 0x205404 := a.pc.trans (ite_eq_left h.valid)
  have rsp : y.regs[4] = b+56 :=
    (a.regs 4 (by decide) (by decide)).trans (h.rsp.trans (BitVec.sub_add_cancel sp 56).symm)
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ Kernel.Proofs.Direct.SlotModel.UserMap.ip205404 rfl unchanged) with
    [rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  all_goals first
    | exact stack.sub 48 8 (by decide)
    | exact Kernel.Proofs.Registry.PC.Journal.stackAvoid (lo 48 (by decide)) (stack.sub 48 8 (by decide)).1
    | skip
  slot_avoid_step (mark _ _ Kernel.Proofs.Direct.SlotModel.UserMap.ip205405 rfl unchanged) with
    [rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  all_goals try simp [rsp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  slot_avoid_step (mark _ _ Kernel.Proofs.Direct.SlotModel.UserMap.ip205408 rfl unchanged) with
    [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  all_goals first
    | exact stack.sub 40 8 (by decide)
    | exact Kernel.Proofs.Registry.PC.Journal.stackAvoid (lo 40 (by decide)) (stack.sub 40 8 (by decide)).1
    | skip
  slot_avoid_step (mark _ _ Kernel.Proofs.Direct.SlotModel.UserMap.ip20540a rfl unchanged) with
    [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  all_goals first
    | exact stack.sub 32 8 (by decide)
    | exact Kernel.Proofs.Registry.PC.Journal.stackAvoid (lo 32 (by decide)) (stack.sub 32 8 (by decide)).1
    | skip
  slot_avoid_step (mark _ _ Kernel.Proofs.Direct.SlotModel.UserMap.ip20540c rfl unchanged) with
    [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  all_goals first
    | exact stack.sub 24 8 (by decide)
    | exact Kernel.Proofs.Registry.PC.Journal.stackAvoid (lo 24 (by decide)) (stack.sub 24 8 (by decide)).1
    | skip
  slot_avoid_step (mark _ _ Kernel.Proofs.Direct.SlotModel.UserMap.ip20540e rfl unchanged) with
    [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  all_goals first
    | exact stack.sub 16 8 (by decide)
    | exact Kernel.Proofs.Registry.PC.Journal.stackAvoid (lo 16 (by decide)) (stack.sub 16 8 (by decide)).1
    | skip
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp [b]
  · intro j hj free
    simp at free
    simp (disch := omega)
    exact a.regs _ hj (by simp; omega)
  · simp [saveMap,b,a.mem,
      a.regs 5 (by decide) (by decide),a.regs 3 (by decide) (by decide),
      a.regs 15 (by decide) (by decide),a.regs 14 (by decide) (by decide),
      a.regs 12 (by decide) (by decide)]

theorem install_page {s : Fin 16} {va sp ret : Addr} {x y : View} (h : MapCaller s va sp ret x)
    (a : PageZero s va sp x y) :
    Kernel.Proofs.Registry.PC.Journal.Cert 3 y (InstalledPage s va sp x y) := by
  have hl : ∀ i : Fin 16, 0x1a00000 ≤ (c6iMetalLayout.slotPml4 i).toNat := by decide
  have area := h.small.pte_area s
  have lower := area.2.2 (pte s va) (Nat.le_refl _) (by omega)
  unfold SlotInit.pages Window at lower
  have root := hl s
  have hi := (Kernel.Proofs.Direct.SlotModel.UserMap.Small.pte_write h.small s).1
  apply AvoidCert.atPc a.pc
  slot_avoid_step (mark _ _ Kernel.Proofs.Direct.SlotModel.UserMap.ip205485 rfl unchanged) with
    [a.phys]
  slot_avoid_step (mark _ _ Kernel.Proofs.Direct.SlotModel.UserMap.ip205489 rfl unchanged) with
    [a.dest]
  all_goals first
    | exact Kernel.Proofs.Direct.SlotModel.UserMap.Small.pte_write h.small s
    | exact Kernel.Proofs.Registry.PC.Journal.stackAvoid (by omega) hi
    | skip
  slot_avoid_step (mark _ _ Kernel.Proofs.Direct.SlotModel.UserMap.ip20548d rfl unchanged) with
    [Kernel.Proofs.Direct.SlotModel.UserMap.incMem64,Kernel.Proofs.Direct.UserMap.incMem64,a.proc]
  all_goals first
    | exact Kernel.Proofs.Direct.SlotModel.UserMap.count_workspace s
    | exact Kernel.Proofs.Registry.PC.Journal.mapCountAvoid s
    | skip
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simpa using a.rsp
  · intro j hj free
    have eq := a.regs j hj free
    simp [mapClobbers] at free
    simp (disch := omega) [eq]

end Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.UserMap

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
registry_journal SlotModel.UserMap.page_to_branch
registry_journal SlotModel.UserMap.prepare_zero
registry_journal SlotModel.HighCopy.zero_tail
registry_journal SlotModel.HighCopy.zero_restore
registry_journal SlotModel.UserMap.map_existing
registry_journal SlotModel.UserMap.after_zero
end Kernel.Proofs.Registry.PC.Journal
