import Kernel.Proofs.ProcessRunOwner
import Kernel.Proofs.HighCertBook

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (OutsideSave SaveCheck stackTF)
open Direct.UserImage (journal acceptable)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
variable {p c i : Fin 16} {rs : Regs} {b d : PlatformState} {o : StepObs}

theorem save_slot (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (h : SaveCheck w e sig p k b d o) (i : Fin 16) :
    Frame (c6iMetalLayout.slotRange i).contains b.cpu.external d.cpu.external := by
  rcases h with (pause | ⟨_,ret⟩) | ⟨ready,clear,pc,arg,save⟩
  · exact pause.stable.mono fun q hq => (NanoTime.slot_outside hw i q hq).1
  · obtain ⟨_,issue,svc⟩ := ret.bus
    have cpu := issue.frame
    rw [(raised_fields (sig k) b).2.2.2.2.1] at cpu
    exact (cpu.mono fun q hq => (NanoTime.slot_outside hw i q hq).2).trans
      (svc.frame.mono fun q hq => (NanoTime.slot_outside hw i q hq).1.2)
  · have fr := (Direct.Schedule.fx_save_kept he ready clear pc arg save).2.2
    refine fr.mono fun q hq => ⟨(NanoTime.slot_outside hw i q hq).1,?_⟩
    intro hit
    have bound := UserState.slot_high (s := i) hq
    have := FxState.Save.region_bounds p hit
    omega

def InheritedBytes (p c : Fin 16) (m n : Ram) : Prop :=
  ∀ (i : Fin 16) (v : Nat) (u : UInt8), userMappedByte n v u i ↔
    (i = c ∧ acceptable m p c ∧ userMappedByte m v u p) ∨
    (¬(i = c ∧ acceptable m p c) ∧ userMappedByte m v u i)

end Kernel.Proofs.Direct.SlotModel.ProcessRun
