import Kernel.Proofs.ScheduleRunStartupInstall

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def StartupBytes (p : Addr) : Prop :=
  Inputs p ∧ offStack p ∧ ¬ Window 0x20d1f0 4 p ∧ ¬ Window 0x20d1f8 4 p

def ChangeBytes (i : Fin 16) (p : Addr) : Prop :=
  Inputs p ∧ ¬ Window 0x123fee0 104 p ∧ ¬ Window 0x20d1f0 4 p ∧
    ¬ Window 0x20d1f8 4 p ∧ ¬ FxState.Save.region i p

variable {i j : Fin 16} {p : Addr}

theorem StartupBytes.context (hp : RoleLoader.ContextRegion i p) : StartupBytes p := by
  unfold RoleLoader.ContextRegion RoleLoader.SavedRegion Window at hp
  rw [RoleLoader.proc_nat] at hp
  refine ⟨.inl (.inl ⟨by omega,by omega⟩),?_,?_,?_⟩
  all_goals simp only [offStack,Window]; omega

theorem StartupBytes.held (hp : HeldBytes i p) : StartupBytes p := by
  have out := hp.offStack
  have k := InstallBytes.held hp
  exact ⟨hp.input,by unfold offStack Window; omega,k.1.2.2,k.2⟩

theorem StartupBytes.install (hp : StartupBytes p) : InstallBytes p := by
  have out := hp.2.1
  unfold offStack Window at out
  exact ⟨⟨hp.1,by unfold Window; omega,hp.2.2.1⟩,hp.2.2.2⟩

theorem ChangeBytes.held (i : Fin 16) (hp : HeldBytes j p) : ChangeBytes i p := by
  have out := hp.offStack
  have k := InstallBytes.held hp
  exact ⟨hp.input,by unfold Window; omega,k.1.2.2,k.2,hp.offSave i⟩

theorem ChangeBytes.install (hp : ChangeBytes i p) : InstallBytes p := by
  have out := hp.2.1
  unfold Window at out
  exact ⟨⟨hp.1,by unfold Window; omega,hp.2.2.1⟩,hp.2.2.2.1⟩

theorem ChangeBytes.context (ne : j ≠ i) (hp : RoleLoader.ContextRegion j p) : ChangeBytes i p := by
  have h := StartupBytes.context hp
  have out := h.2.1
  unfold offStack Window at out
  refine ⟨h.1,by unfold Window; omega,h.2.2.1,h.2.2.2,?_⟩
  unfold RoleLoader.ContextRegion RoleLoader.SavedRegion Window at hp
  rw [RoleLoader.proc_nat] at hp
  unfold FxState.Save.region Window
  rw [FxState.slot_nat]
  omega

end Kernel.Proofs.Direct.SlotModel.Schedule
