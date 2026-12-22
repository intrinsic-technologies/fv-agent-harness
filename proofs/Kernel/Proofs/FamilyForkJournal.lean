import Kernel.Proofs.ProcessRunAdvance
import Kernel.Proofs.RegistryPCMxLaunch
import Kernel.Proofs.RegistryPCJournalRule
import Kernel.Proofs.SysTransitionSchedule

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Registry (roleBytes fileBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem raxKept (i : Fin 16) (v : Addr) :
    Avoids Kernel.Proofs.Registry.PC.Journal.kept (Write.store (raxCell i) v).journal := by
  have lo := rax_nat i
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rintro p hp (⟨j,h⟩ | ⟨j,h⟩ | h)
    · unfold Window at hp h
      by_cases eq : i.val = j.val <;> omega
    · unfold Window at hp h
      by_cases eq : i.val = j.val <;> omega
    · unfold Window at hp
      omega

theorem _root_.Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.SysTransition.result_store
    {x y : View} {i : Fin 16} (h : Testing i x 0x200cd1 y) :
    Kernel.Proofs.Registry.PC.Journal.Cert 2 y (Unwind (memStore x.ram (raxCell i) x.regs[0])) := by
  apply AvoidCert.atPc h.ip
  slot_avoid_step (mark _ _ ip200cd1 rfl unchanged) with [h.stride,rax_cell,h.value]
  · exact rax_inside i
  · exact raxKept i _
  refine AvoidCert.jump (mark _ _ ip200cd8 rfl unchanged) 0x200ce7 (by decide) (by decide) rfl ?_
  exact .done ⟨rfl,h.sp,h.bx,by simp [h.mem]⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
registry_journal SlotModel.ProcessRun.fork_start
end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem _root_.Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.ProcessRun.fork_push
    (rs : Regs) (fl : Addr) (m : Ram) (p : Fin 16)
    (caller : rs[7] = entryAddr p) (can : memLoad m (fieldAddr p 712) 32 ≠ 0)
    (sp : rs[4] = 0x123ff18) (ret : memLoad m 0x123ff18 64 = 0x200cae) (space : ¬pidFull m) :
    Kernel.Proofs.Registry.PC.Journal.Cert 15 ⟨0x2013f0,rs,fl,m⟩ (ForkPushed rs m p) := by
  apply AvoidCert.bind (k := 10)
    (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.ProcessRun.fork_start rs fl m p caller can)
  intro y h
  have pc := h.pc
  rw [ite_eq_right space] at pc
  have stack := (h.keep 4 (by decide) (by decide)).trans sp
  have bp := h.keep 5 (by decide) (by decide)
  have bx := h.keep 3 (by decide) (by decide)
  have r12 := h.keep 12 (by decide) (by decide)
  have r14 := h.keep 14 (by decide) (by decide)
  have r15 := h.keep 15 (by decide) (by decide)
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip201414 rfl unchanged) with [stack,bp,h.ram]
  · slot_guard []
  · exact Kernel.Proofs.Registry.PC.Journal.above (by decide) (by decide)
  slot_avoid_step (mark _ _ ip201415 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip201418 rfl unchanged) with [r15]
  · slot_guard []
  · exact Kernel.Proofs.Registry.PC.Journal.above (by decide) (by decide)
  slot_avoid_step (mark _ _ ip20141a rfl unchanged) with [r14]
  · slot_guard []
  · exact Kernel.Proofs.Registry.PC.Journal.above (by decide) (by decide)
  slot_avoid_step (mark _ _ ip20141c rfl unchanged) with [r12]
  · slot_guard []
  · exact Kernel.Proofs.Registry.PC.Journal.above (by decide) (by decide)
  slot_avoid_step (mark _ _ ip20141e rfl unchanged) with [bx]
  · slot_guard []
  · exact Kernel.Proofs.Registry.PC.Journal.above (by decide) (by decide)
  slot_avoid_step (mark _ _ ip20141f rfl unchanged) with []
  slot_avoid_step (mark _ _ ip201422 rfl unchanged) with [Direct.Form.imm32X]
  slot_avoid_step (mark _ _ ip201428 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip20142f rfl unchanged) with []
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,?_,?_,?_,by simp,by simp,rfl,fork_saved rs ret⟩
  · simpa using (h.keep 7 (by decide) (by decide)).trans caller
  · simpa using h.ax
  · simpa using h.keep 13 (by decide) (by decide)

end Kernel.Proofs.Direct.SlotModel.ProcessRun

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
registry_journal SlotModel.ProcessRun.ForkEntry.search
registry_journal SlotModel.ProcessRun.ForkEntry.exhausted
end Kernel.Proofs.Registry.PC.Journal
