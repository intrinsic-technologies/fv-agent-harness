import Kernel.Proofs.ScheduleRunRetryReturnSites
import Kernel.Proofs.SysTransitionSchedule
import Kernel.Proofs.RegistryPCJournal

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule Kernel.Proofs.KernelObjects.Dispatch
open Kernel.Proofs.Direct.LoaderBoundary (Avoids AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition (raxCell rax_nat rax_cell rax_inside)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {x : View} {v : Fin 16}

theorem retry_compare (pc : x.pc = 0x2085d4) :
    Registry.PC.Journal.Cert 3 x (fun y =>
      y.pc = (if x.regs[0] = kBlock then 0x2085f0 else 0x2085e3) ∧
      KeepsRegs [1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip2085d4 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip2085de rfl unchanged) with []
  refine AvoidCert.jcc (mark _ _ ip2085e1 rfl unchanged) 0x2085f0 0x2085e3
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,?_,rfl⟩
  · change (if condHolds 4 (StatusFlags.ofRFLAGS
      ((cmpSpec x.regs[0] kBlock).store x.flags)) then (0x2085f0 : Addr) else 0x2085e3) = _
    have eq : condHolds 4 (cmpSpec x.regs[0] kBlock) = (x.regs[0] == kBlock) :=
      cmpSpec_ZF _ _
    rw [StatusFlags.ofRFLAGS_store,eq]
    simp only [beq_iff_eq]
    rfl
  intro j hj keep
  simp at keep
  simp [Ne.symm keep]

theorem retry_rax_free (i : Fin 16) (result : Addr) :
    Avoids Registry.PC.Journal.kept (Write.store (raxCell i) result).journal := by
  have := rax_nat i
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate; simp only [BitVec.reduceToNat]; omega
  · unfold Separate; simp only [BitVec.reduceToNat]; omega
  · rintro p hp (⟨j,h⟩ | ⟨j,h⟩ | h)
    · unfold Window at hp h
      by_cases eq : i.val = j.val <;> omega
    · unfold Window at hp h
      by_cases eq : i.val = j.val <;> omega
    · unfold Window at hp
      omega

theorem retry_rax (pc : x.pc = 0x2085e3) (off : x.regs[14] = stride v) :
    Registry.PC.Journal.Cert 1 x (fun y =>
      y.pc = 0x2085ea ∧ y.regs = x.regs ∧ y.ram = memStore x.ram (raxCell v) x.regs[0]) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip2085e3 rfl unchanged) with [off,rax_cell]
  · exact rax_inside v
  · exact retry_rax_free v _
  apply AvoidCert.done
  exact ⟨rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
