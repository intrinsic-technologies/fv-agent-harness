import Kernel.Proofs.FamilyForkJournal
import Kernel.Proofs.AssemblyLeafRule

namespace Kernel.Proofs.Registry.PC.PhysicalJournal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct Direct.SlotModel.SysTransition
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.NetRun.DenialVisit (widenStore Widen)
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem raxKeptLeaf (i : Fin 16) (v : Addr) :
    Avoids (Widen Journal.kept) (Write.store (raxCell i) v).journal := by
  have base := rax_nat i
  apply widenStore (raxKept i v) (by omega)
  intro p hp hit
  unfold Window at hp
  rcases hit with (cur|⟨j,role⟩)|pid|(clock|rtc)|budget|admin
  · unfold Window at cur
    omega
  · unfold Window at role
    by_cases eq : i.val = j.val <;> omega
  · unfold Window at pid
    omega
  · unfold Window at clock
    omega
  · unfold Window at rtc
    omega
  · unfold NetRun.BudgetBytes Window at budget
    omega
  · unfold Window at admin
    omega

theorem Checked.SlotModel.SysTransition.result_store
    {x y : View} {i : Fin 16} (h : Testing i x 0x200cd1 y) :
    Cert 2 y (Unwind (memStore x.ram (raxCell i) x.regs[0])) := by
  apply AvoidCert.atPc h.ip
  slot_avoid_step (markOther _ _ ip200cd1 rfl unchanged rfl) with [h.stride,rax_cell,h.value]
  · exact rax_inside i
  · exact raxKeptLeaf i _
  refine AvoidCert.jump (markOther _ _ ip200cd8 rfl unchanged rfl) 0x200ce7 (by decide) (by decide) rfl ?_
  exact .done ⟨rfl,h.sp,h.bx,by simp [h.mem]⟩

registry_journal SlotModel.SysTransition.Reply.nonblocking
leaf_journal SlotModel.SysTransition.Reply.nonblocking

end Kernel.Proofs.Registry.PC.PhysicalJournal
