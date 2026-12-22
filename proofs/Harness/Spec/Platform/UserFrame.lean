import Harness.Spec.KernelCompat
import Harness.Spec.Platform.Route

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.Device
open Harness.Spec.KernelCompat
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

variable [deployment : Harness.Spec.Deployment]

def Confined := ConfinementGuarantee large deployment.destination

structure User (r : KernelRun) (n : Nat) (i : Fin 16) : Prop where
  ordinary : r.signals = noSignals
  ring : (r.state n).cpu.CPL = 3
  active : large.layout.activeSlotOfCR3 (r.state n).cpu.CR3 = some i
  covered : r.Covered (n+1)

variable {r : KernelRun} {n : Nat} {i : Fin 16}

theorem User.dma (proof : Confined) (u : User r n i) :
    Dma.stepConfined KernelLinkMap.pinned large r.world r.env r.signals r.initial n :=
  (proof.confinement.ring3Step _ _ r.signals _ r.boot n i u.covered u.ring u.active).2.1

theorem User.retired (proof : Confined) (u : User r n i) {mem : Ram}
    (read : retiredMemory r.env (steppedWith r.env r.signals r.initial n) = some mem) :
    AgreeOn (NicMemory large r.world) (r.state n).cpu.external mem := by
  obtain ⟨_, m, retired, cpu, _⟩ := u.dma proof
  cases Option.some.inj (retired.symm.trans read)
  intro p hit
  have same : steppedWith r.env r.signals r.initial n = r.state n := by
    rw [u.ordinary, steppedWith_noSignals, r.state_eq u.ordinary]
  rw [same] at cpu
  exact (cpu p hit).symm

theorem User.unchanged (proof : Confined) (u : User r n i) (p : BitVec 64)
    (slot : ¬(large.layout.slotRange i).contains p)
    (trap : ¬TrapFrameBytes large.layout p) (nic : ¬NicMemory large r.world p) :
    (r.state (n+1)).cpu.external[p]? = (r.state n).cpu.external[p]? := by
  have frame := (proof.confinement.ring3Step _ _ r.signals _ r.boot n i
    u.covered u.ring u.active).2.2.2
  rcases frame with ⟨_,steady⟩ | ⟨_,_,enter⟩
  · exact steady p slot nic
  · refine enter p slot trap ?_ nic
    rintro ⟨_, ⟨j, _, signal⟩, _⟩
    rw [u.ordinary] at signal
    contradiction

end JobChannel.HTTPS.Agent.Device
