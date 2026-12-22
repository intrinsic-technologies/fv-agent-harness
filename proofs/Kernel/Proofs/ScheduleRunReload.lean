import Kernel.Proofs.ScheduleRunSwitch

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem reload_step [inst : Bindings] {s : BusCpu} (h : Input s) (pc : s.RIP = 0x2074ec)
    (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation) (i : Option (Fin 16))
    (src : s.GPR[7] = root i) (current : s.CR3 = root i) :
    let t := afterWriteCr3 s (root i)
    X86.Machine.step s = some (.next t) ∧
    Realizes s t ⟨0x2074ef,s.GPR,s.RFLAGS,.none⟩ ∧
    residue t = record 3 .pure (fun _ => false) (eraseBus s) := by
  have installed : Installed s.external.ram i := by
    have selected := active_root i
    rw [← current] at selected
    rcases h.core.mapping.path with hr | ⟨j,hr,branch⟩
    · rw [hr] at selected
      have eq : none = i := (active_root none).symm.trans selected
      rw [← eq]
      trivial
    · rw [hr] at selected
      have eq : some j = i := (active_slot j).symm.trans selected
      rw [← eq]
      exact branch
  obtain ⟨step,_,ip,_,_,_⟩ := switch_step h pc vmx i src installed
  refine ⟨step,⟨?_,ip,rfl,rfl,rfl,.same⟩,?_⟩
  all_goals
    dsimp only [afterWriteCr3]
    rw [← current,finishDecoded_of_clear _ {transferInput s 3 with CR3 := s.CR3}
      h.armed.ready.repeatClear] <;> rfl

end Kernel.Proofs.Direct.Schedule
