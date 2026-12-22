import Kernel.Proofs.UserMapRunSlotPageSites
import Kernel.Proofs.UserMapRunReturn

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace UserMap
open Kernel.Proofs.Direct.UserMap (MapArgs MapCaller MapReturn MapReturned PageAt MapChecked
  ValidPage Small bottom pte pageBranch page_branch mapClobbers)
variable {s : Fin 16} {va sp ret b : Addr} {x y : View}

theorem Small.pte_write (h : Small va) (s : Fin 16) : Inside Workspace (pte s va) 8 :=
  insideCell s (p := 3+(Direct.UserMap.dir va).val) (by omega)
    (by have := h.dir_lt; omega) (Direct.UserMap.idx va)

theorem MapArgs.area (h : MapArgs s va sp ret x) : Inside Workspace (bottom sp) 64 := by
  have := h.bottom_nat
  have := h.room
  have := h.hi
  exact ⟨by omega,by omega,fun p lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem restore_map (area : Inside Workspace b 64) (low : ret.toNat < 2^30)
    (a : MapReturn b ret x y) : Cert 7 y (MapReturned b ret x y) := by
  have stack : Inside Inputs b 64 := area.mono fun _ => Workspace.input
  have w := a.words
  apply Cert.atPc a.pc
  slot_step ip205494 with []
  slot_step ip205496 with []
  · rw [a.rsp]; exact stack.sub 16 8 (by decide)
  slot_step ip205497 with [a.rsp,BitVec.add_assoc]
  · exact stack.sub 24 8 (by decide)
  slot_step ip205499 with [BitVec.add_assoc]
  · exact stack.sub 32 8 (by decide)
  slot_step ip20549b with [BitVec.add_assoc]
  · exact stack.sub 40 8 (by decide)
  slot_step ip20549d with []
  · exact stack.sub 48 8 (by decide)
  simp [BitVec.add_assoc]
  refine Cert.retTo ip20549e ret low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using stack.sub 56 8 (by decide)
  · simpa [View.sp,View.reg] using w.top
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simp [View.put]
  · intro j hj free
    by_cases saved : j = 3 ∨ j = 5 ∨ j = 12 ∨ j = 14 ∨ j = 15
    · rcases saved with rfl|rfl|rfl|rfl|rfl
      · simpa [View.put] using w.bx
      · simpa [View.put] using w.bp
      · simpa [View.put] using w.r12
      · simpa [View.put] using w.r14
      · simpa [View.put] using w.r15
    simp at free
    simp (disch := omega) [View.put]
    exact a.regs j hj (by simp [mapClobbers]; omega)

theorem branch_page (h : MapCaller s va sp ret x) (a : PageAt s va sp x 0x205462 y) :
    Cert 2 y (PageAt s va sp x (pageBranch x.ram s va)) := by
  have cell := h.small.pte_area s
  have first : Inside (SlotInit.pages s) (pte s va) 1 := by
    simpa using cell.sub 0 1 (by decide)
  have safe : Inside Inputs (pte s va) 1 := by
    have v := Small.pte_write h.small s
    exact ⟨first.1,first.2.1,fun p lo hi => Workspace.input (v.2.2 p lo (by omega))⟩
  have read : memLoad y.ram (pte s va) 8 = memLoad x.ram (pte s va) 8 := by
    rw [a.mem]; exact h.saved_pages.load first
  apply Cert.atPc a.pc
  slot_step ip205462 with [Direct.FsRecovery.Form16.test8,a.cell,read]
  · exact safe
  refine Cert.jcc ip205466 0x205494 0x205468 (by decide +kernel) (by decide) (by decide) rfl ?_
  direct_normalize
  apply Cert.done
  refine ⟨?_,a.rsp,a.slot,a.delta,a.table,a.cell,a.proc,a.regs,a.mem⟩
  exact page_branch h.tree h.small _

end UserMap

slot_rule UserMap.map_checked
slot_rule UserMap.save_map
slot_rule UserMap.locate_page
slot_rule UserMap.page_to_branch
slot_rule UserMap.prepare_zero
slot_rule UserMap.install_page
slot_rule UserMap.map_existing

end Kernel.Proofs.Direct.SlotModel
