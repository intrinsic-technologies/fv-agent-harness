import Kernel.Proofs.ChildBirthHistory
import Kernel.Proofs.PrepMsrKillStores

namespace Kernel.Proofs.Direct.ChildBirth
open X86.Machine Kernel.Spec.Platform
open ProcessRun (ProcStore RoleStep field_load)
open SlotModel.Kill (fieldEq stateWord)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

variable {a c : PlatformState} {v : Fin 16}

theorem Kept.release (w : ProcStore a c v 688 0#64) : Kept a.cpu.external c.cpu.external := by
  intro p used
  have ne : v ≠ p := by
    intro eq
    subst p
    exact used ((field_load c v (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec (RoleStep.release w).2))
  have st : stateWord c.cpu.external p = stateWord a.cpu.external p :=
    fieldEq (w.apart (by decide) (by decide) (by decide) (.inl ne)) (by decide)
  exact ⟨fun free => used (st.trans free),
    fieldEq (w.apart (by decide) (by decide) (by decide) (.inl ne)) (by decide)⟩

theorem Kept.parent (w : ProcStore a c v 696 0#32) : Kept a.cpu.external c.cpu.external := by
  intro p used
  have st : stateWord c.cpu.external p = stateWord a.cpu.external p :=
    fieldEq (w.apart (by decide) (by decide) (by decide) (.inr (.inr (by decide)))) (by decide)
  exact ⟨fun free => used (st.trans free),
    fieldEq (w.apart (by decide) (by decide) (by decide) (.inr (.inr (by decide)))) (by decide)⟩

theorem Kept.state {word : BitVec 32} (w : ProcStore a c v 688 word)
    (old : stateWord a.cpu.external v ≠ 0) : Kept a.cpu.external c.cpu.external := by
  intro p used
  refine ⟨?_,fieldEq (w.apart (by decide) (by decide) (by decide) (.inr (.inl (by decide))))
    (by decide)⟩
  by_cases ne : v = p
  · exact ne ▸ old
  have st : stateWord c.cpu.external p = stateWord a.cpu.external p :=
    fieldEq (w.apart (by decide) (by decide) (by decide) (.inl ne)) (by decide)
  exact fun free => used (st.trans free)

end Kernel.Proofs.Direct.ChildBirth
