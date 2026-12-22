import Harness.Proofs.IrqSimulation
import Harness.Proofs.PipeRingIsolation

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Irq
open X86 X86.Machine Kernel.Spec Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Layout Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Harness.Spec.Runtime X86Proofs
open JobChannel.HTTPS.Agent.Device

structure UserSimulation (v : View) (n : Nat) : Prop where
  covered : v.Covered (n+1) → v.real.Covered (v.hit n+1)
  hit_resume : ResumesAs (v.state n).cpu (v.real.state (v.hit n)).cpu
  cpu : CpuAgreement v.env (v.state n) (JobChannel.HTTPS.Agent.Device.before v.real (v.hit n))
  hit_ram : ∀ x : Word, ¬ Ist2Frame x →
    (v.real.state (v.hit n)).cpu.external[x]? = (v.state n).cpu.external[x]?
  after : ∀ x : Word, x.toNat < 0x220000 →
    (v.real.state (v.hit n+1)).cpu.external[x]? = (v.state (n+1)).cpu.external[x]?

namespace Device

structure User [_deployment : Harness.Spec.Deployment] (v : View) (n : Nat) (i : Fin 16) : Prop where
  simulation : UserSimulation v n
  ring : (v.state n).cpu.CPL = 3
  active : large.layout.activeSlotOfCR3 (v.state n).cpu.CR3 = some i
  covered : v.Covered (n+1)

variable {v : View} {n : Nat} {σ : Type} {i : Fin 16}
  {action : Action σ} {m : Monitor σ}

theorem User.hitCovered (u : User v n i) : v.real.Covered (v.hit n+1) :=
  u.simulation.covered u.covered

theorem User.hitRing (u : User v n i) : (v.real.state (v.hit n)).cpu.CPL = 3 :=
  (u.simulation.hit_resume).1.trans u.ring

theorem User.hitActive (u : User v n i) :
    large.layout.activeSlotOfCR3 (v.real.state (v.hit n)).cpu.CR3 = some i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cr3,_⟩ := u.simulation.hit_resume
  rw [cr3]
  exact u.active

theorem User.driven (kernel : Kernel) (proof : Confined) (u : User v n i)
    (sync : Synced m v n) (env : action.input = environment v.env m.bus.index)
    (empty : action.writes = []) (zero : action.count = 0) :
    Driven action m.bus v n := by
  have frame := proof.confinement.ring3Step _ _ v.real.signals _ v.real.boot
    (v.hit n) i u.hitCovered u.hitRing u.hitActive
  obtain ⟨_,ret,eq,cpu,_⟩ := frame.2.1
  have actual : memory v.env (JobChannel.HTTPS.Agent.Device.before v.real (v.hit n)) = some ret := eq
  obtain ⟨printsAt,out⟩ := u.simulation.cpu.outputs
  obtain ⟨mem,retired,same⟩ := out ret actual
  refine quiet sync env ?_ empty ?_
  · intro b read x hit
    cases Option.some.inj (retired.symm.trans read)
    have cfg : m.bus.cfg = Boot.card v.real.world.deviceMac :=
      (congrArg NicState.cfg sync.device.nic.symm).trans (v.cfg n)
    rw [cfg] at hit
    have nic : NicMemory large v.real.world x := by
      rcases hit with dma | bar
      · exact .inl dma
      · refine .inr ?_
        rw [Boot.geometry v.real.boot.1]
        exact bar
    have fixed : ret[x]? = (JobChannel.HTTPS.Agent.Device.before v.real (v.hit n)).cpu.external[x]? :=
      cpu x nic
    rw [JobChannel.HTTPS.Agent.Device.raised_ram] at fixed
    exact (u.simulation.hit_ram x (device_off hit)).symm.trans
      (fixed.symm.trans (same x (device_off hit)))
  · unfold before
    rw [printsAt]
    change _ = prints v.real.env _
    rw [prints_eq (scheduled kernel v.real (v.hit n) u.hitCovered),
      (kernel.step v.real (v.hit n) u.hitCovered).uart (v.hit n) (Nat.le_refl _) u.hitRing]
    exact zero

end Device

namespace Pipes

variable {v : View} {k : Nat} {x : Word}

private theorem awayUser {i : Fin 16} (r : JobChannel.HTTPS.Agent.KernelRun) (low : x.toNat < 0x220000) :
    ¬(large.layout.slotRange i).contains x ∧ ¬TrapFrameBytes large.layout x ∧
      ¬NicMemory large r.world x := by
  have slot : ∀ j : Fin 16, 0x220000 ≤ (large.layout.slotRange j).base.toNat := by decide +kernel
  have stk : 0x220000 ≤ (kernelStackTop large.layout - 48#64).toNat := by decide
  have dbg : 0x220000 ≤ (debugStackTop large.layout - 48#64).toNat := by decide
  have dma : 0x220000 ≤ large.layout.nicDma.base.toNat := by decide
  have mmio : 0x220000 ≤ r.world.nicMmioBase.toNat := by rw [Boot.geometry r.boot.1]; decide
  have out : ∀ b : Word, 0x220000 ≤ b.toNat → ∀ n : Nat, ¬ (PhysRange.mk b n).contains x :=
    fun _ lo _ hit => (Nat.not_le_of_gt low) (Nat.le_trans lo hit.1)
  exact ⟨out _ (slot i) _,fun trap => trap.elim (out _ stk _) (out _ dbg _),
    fun hit => hit.elim (out _ dma _) fun rest => out _ mmio _ rest⟩

theorem userStays {i : Fin 16} (proof : Confined) (u : Device.User v k i) :
    ∀ x : Word, x.toNat < 0x220000 →
      (v.state (k+1)).cpu.external[x]? = (v.state k).cpu.external[x]? := by
  intro x lo
  obtain ⟨slot,trap,nic⟩ := awayUser (i := i) v.real lo
  have frame := (proof.confinement.ring3Step _ _ v.real.signals _ v.real.boot
    (v.hit k) i u.hitCovered u.hitRing u.hitActive).2.2.2
  have off := outside_ist2 (x := x) (by omega)
  rw [← u.simulation.after x lo,
    ← u.simulation.hit_ram x off]
  rcases frame with ⟨_,steady⟩ | ⟨_,_,enter⟩
  · exact steady x slot nic
  · exact enter x slot trap (fun h => off (ist2_iff.mpr h.2.2)) nic

end Pipes
end JobChannel.HTTPS.Agent.Low.Irq
