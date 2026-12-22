import Kernel.Proofs.ScheduleRunBootPick
import Kernel.Proofs.SlotModelHistoryRule

namespace Kernel.Proofs.Direct.SlotModel.Schedule.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum slot_stride proc_addr)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_workspace)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

abbrev records (p : Addr) := Registry.roleBytes p ∨ Registry.fileBytes p
abbrev Proof := AvoidCert records SysTransition.History.Site

theorem bounds {p : Addr} (h : records p) : 0x20d210 ≤ p.toNat ∧ p.toNat < 0x222ae0 := by
  rcases h with ⟨i,r⟩ | f
  · unfold Window at r
    omega
  · exact Registry.file_bounds f

theorem control {a : Addr} {v : BitVec 32} (hi : a.toNat + 4 ≤ 0x20d210) :
    Avoids records (Write.store a v).journal := by
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate; simp only [BitVec.reduceToNat]; omega
  · unfold Separate; simp only [BitVec.reduceToNat]; omega
  · intro p hw hp
    have := bounds hp
    unfold Window at hw
    omega

theorem stack {a v : Addr} (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
    Avoids records (Write.store a v).journal := by
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate; simp only [BitVec.reduceToNat]; omega
  · unfold Separate; simp only [BitVec.reduceToNat]; omega
  · intro p hw hp
    have := bounds hp
    unfold Window at hw
    omega

variable {i j : Fin 16} {x y : View} {m : Ram} {a : Addr}

theorem write_owner (pc : x.pc = 0x201f90) (sp : x.regs[4] = 0x123ff20)
    (saved : Locals i x.regs) : Proof 1 x (AtCurrent i (setOwner x.ram i)) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip201f90 rfl sameMx) with [Form.store32X,saved.idx]
  · exact fpuOwner
  · exact control (by decide)
  apply AvoidCert.done
  refine ⟨rfl,sp,saved,rfl,?_⟩
  exact read_back _ _ _ rfl (by decide)

theorem write_current (pc : x.pc = 0x201fba) (sp : x.regs[4] = 0x123ff20)
    (saved : Locals i x.regs) (owned : owner x.ram = (slotNum i).setWidth 32) :
    Proof 1 x (AtRestore i (setCurrent x.ram i)) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip201fba rfl sameMx) with [Form.store32X,saved.idx]
  · exact currentSlot
  · exact control (by decide)
  apply AvoidCert.done
  refine ⟨rfl,sp,saved,rfl,read_back _ _ _ rfl (by decide),?_⟩
  unfold owner setCurrent
  rw [read_past _ _ _ _ _ (by decide)]
  exact owned

end Kernel.Proofs.Direct.SlotModel.Schedule.Journal
