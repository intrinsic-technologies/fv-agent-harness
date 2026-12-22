import Kernel.Proofs.ProcessLaunchVisit

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false

namespace Kernel.Proofs.Direct.ProcessLaunch
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

def ServiceFirst : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k : Nat},
    Booted pin w e b → FirstUser (traceWith e sig b) k →
    ProcessView.FirstVisit (traceWith e sig b) 0 k ∧
    ProcessView.Fresh (traceWith e sig b k)
      (BitVec.ofNat 64 (Elf.elfEntry w.elfService)) 0x103feffc0 ∧
    ProcessSwitch.FetchClear (traceWith e sig b k) ∧
    ∀ t, ProcessView.FirstVisit (traceWith e sig b) 0 t →
      ProcessView.Fresh (traceWith e sig b t)
        (BitVec.ofNat 64 (Elf.elfEntry (ProcessView.image w 0))) 0x103feffc0 ∧
      ProcessView.Unchanged 0 (traceWith e sig b k) (traceWith e sig b t)

theorem serviceFirst : ServiceFirst := by
  intro w e sig b k boot first
  have here := firstUser boot first
  obtain ⟨cfirst,_,same⟩ := chosen boot first
  have fresh : ProcessView.Fresh (traceWith e sig b k)
      (BitVec.ofNat 64 (Elf.elfEntry w.elfService)) 0x103feffc0 := by
    rw [same k (Nat.le_refl _)]
    exact firstFresh boot cfirst
  refine ⟨⟨here,fun j lt u => first.2 j lt u.1⟩,fresh,?_,?_⟩
  · rw [same k (Nat.le_refl _)]
    obtain ⟨_,_,_,path⟩ := firstTrace boot cfirst
    exact ProcessSwitch.bootClear path.result
  · intro t visit
    have eq : t = k := Nat.le_antisymm
      (Nat.le_of_not_lt fun lt => visit.2 k lt here)
      (Nat.le_of_not_lt fun lt => first.2 t lt visit.1.1)
    subst t
    exact ⟨fresh,unchanged_refl 0 _⟩

end Kernel.Proofs.Direct.ProcessLaunch
