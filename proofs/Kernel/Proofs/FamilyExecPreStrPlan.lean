import Kernel.Proofs.FamilyExecPreStrCaller
import Kernel.Proofs.SlotPhysTrack

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem strbuf_off {p : Addr} (lo : 0x210b20 ≤ p.toNat) (hi : p.toNat < 0x211b20) :
    ¬ StackCopy.PhysKeep p := by
  intro h
  rcases h with c | g | pid | budget | admin
  · rcases c with t | cb
    · rcases t with park | files
      · rcases park with ⟨j,hj⟩ | hw | hw | ⟨i,hw⟩ | ⟨q,hw⟩
        · have := j.isLt
          rw [hj,SysTransition.filter_nat] at lo
          omega
        · unfold Window at hw
          omega
        · unfold Window at hw
          omega
        · have := i.isLt
          unfold Window at hw
          omega
        · rcases hw with hw | hw
          · unfold Window at hw
            rw [SysTransition.pipe_nat] at hw
            omega
          · have := hw.bounds
            omega
      · rcases files with ⟨i,hw⟩ | hw
        · have := i.isLt
          unfold Window at hw
          omega
        · omega
    · rcases cb with hw | hw <;> (unfold Window at hw; omega)
  · rcases g with hw | ⟨i,hw⟩
    · unfold Window at hw
      omega
    · have := i.isLt
      unfold Window at hw
      omega
  · unfold StackCopy.PidWord Window at pid
    omega
  · unfold NetRun.BudgetBytes at budget
    (try unfold Window at budget)
    omega
  · unfold StackCopy.AdminWord Window at admin
    omega

theorem str_away {x : View} {L : Addr} (dst : x.regs[6] = L + 0x210b20)
    (room : x.regs[1] = 0x1000 - L) (len : L.toNat ≤ 0x1000) :
    ∀ l, l < x.regs[1].toNat → ¬ StackCopy.PhysKeep (x.regs[6] + bump l) := by
  intro l hl
  obtain ⟨e1, e2⟩ := strbuf_bounds len
  rw [room,e2] at hl
  rw [dst]
  have h : (L + 0x210b20 + bump l).toNat = (L + 0x210b20).toNat + l :=
    addr_sum _ l (by omega)
  exact strbuf_off (by omega) (by omega)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {i : Fin 16}

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
