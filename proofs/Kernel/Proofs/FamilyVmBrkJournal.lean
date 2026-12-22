import Kernel.Proofs.FamilyVmJournal
import Kernel.Proofs.UserAllocRunBrkReduce

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.ProcessRun (entryAddr fieldAddr field_nat)
open Direct.UserAlloc (BrkBounds)
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.UserAlloc (stack8)
open SlotModel.UserAlloc.Brk (Entered Rounded ShrinkCall Commit stack allowed newTop oldTop)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

theorem brkAvoid (s : Fin 16) (v : Addr) :
    Avoids kept (Write.store (fieldAddr s 0x2f0) v).journal := by
  have lo := field_nat s (off := 0x2f0) (by decide)
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rintro p hp (⟨j,h⟩ | ⟨j,h⟩ | h)
    · unfold Window at hp h
      by_cases eq : s.val = j.val <;> omega
    · unfold Window at hp h
      by_cases eq : s.val = j.val <;> omega
    · unfold Window at hp
      omega

section
variable {s : Fin 16} {x y : View} {pc : Addr}

theorem Checked.SlotModel.UserAlloc.Brk.upper (ip : x.pc = 0x201090) (arg : x.regs[7] = entryAddr s)
    (sp : x.regs[4] = 0x123ff18) :
    Journal.Cert 12 x (Entered s x (if x.regs[6].toNat ≤ 0x102000000 then 0x2010b4 else 0x201153)) := by
  apply AvoidCert.atPc ip
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201090 rfl Mx.unchanged) with [sp]
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201091 rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201094 rfl Mx.unchanged) with []
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201096 rfl Mx.unchanged) with []
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201098 rfl Mx.unchanged) with []
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20109a rfl Mx.unchanged) with []
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20109c rfl Mx.unchanged) with []
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20109d rfl Mx.unchanged) with []
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20109e rfl Mx.unchanged) with [arg]
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip2010a1 rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip2010ab rfl Mx.unchanged) with []
  apply AvoidCert.jcc32 (Mx.mark _ _ SlotModel.UserAlloc.ip2010ae rfl Mx.unchanged)
    0x201153 0x2010b4 (by decide +kernel) (by decide) (by decide)
  · first | rfl | simp
  all_goals try direct_normalize
  apply AvoidCert.done
  refine ⟨?_,?_,?_,?_,?_,rfl⟩
  · have ja : condHolds 7#4 (cmpSpec x.regs[6] 0x102000000#64) =
        decide (0x102000000 < x.regs[6].toNat) := PrepParams.cmp_ja _ _
    simp only [ja,decide_eq_true_eq]
    split <;> split <;> first | rfl | omega
  · simp
  · simp
  · simp
  · simp
end

section
variable {s : Fin 16} {x y : View}

theorem Checked.SlotModel.UserAlloc.Brk.callShrink (h : Rounded s x 0x20115e y) :
    Journal.Cert 4 y (ShrinkCall s x) := by
  apply AvoidCert.atPc h.rip
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20115e rfl Mx.unchanged) with [h.proc]
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201161 rfl Mx.unchanged) with [h.arg]
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201164 rfl Mx.unchanged) with [h.future]
  apply AvoidCert.call (Mx.mark _ _ SlotModel.UserAlloc.ip201167 rfl Mx.unchanged)
    0x205520 0x20116c (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  all_goals try direct_normalize
  · rw [h.sp]; exact stack8 (by decide) (by decide)
  · rw [h.sp]; exact above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [h.sp]
  · simp
  · simpa using h.proc
  · simp
  · simp
  · simpa using h.size
  · simp [h.ram,h.sp]

theorem Checked.SlotModel.UserAlloc.Brk.commit (h : Commit s x y) (b : BrkBounds x.ram s)
    (ok : allowed s x) : Journal.Cert 2 y (SlotModel.UserAlloc.Brk.Exit s x x.regs[6]) := by
  have write : Inside SlotModel.Workspace (fieldAddr s 0x2f0) 8 := by
    have pos := field_nat s (off := 0x2f0) (by decide)
    exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20116f rfl Mx.unchanged) with [h.proc,h.arg]
  · exact write
  · exact brkAvoid s _
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201176 rfl Mx.unchanged) with [h.arg]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,h.mem.words,h.mem.write b ok⟩
  · simpa using h.sp
  · simp
end

registry_journal SlotModel.UserAlloc.Brk.check
registry_journal SlotModel.UserAlloc.Brk.refused
registry_journal SlotModel.UserAlloc.Brk.round
registry_journal SlotModel.UserAlloc.Brk.compareTop
registry_journal SlotModel.UserAlloc.Brk.afterShrink
registry_journal SlotModel.UserAlloc.Brk.success
registry_journal SlotModel.UserAlloc.user_unmap_range

end Kernel.Proofs.Registry.PC.Journal
