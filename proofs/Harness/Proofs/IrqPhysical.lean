import Harness.Proofs.IrqCuts
import Harness.Proofs.IrqCoreFlow

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees Harness.Spec.Runtime
open IrqMemory Channel
open Sched (M)
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Protected)

variable {r : KernelRun} {k l u t : Nat} {v : Irq.View}
  {root ret sp ans : Word} {P Q : Word → Prop} {A : Nat → Prop}

namespace Irq.Simulation
variable (s : Simulation v)
include s

theorem footprint (ord : k ≤ l)
    (tick : ∀ i, k ≤ i → i < l → ∀ x : Word, x.toNat < 0x1200000 → ¬ P x →
      (v.state (i+1)).cpu.external[x]? = (v.state i).cpu.external[x]?)
    (frame : ∀ x, Protected x → ¬ P x →
      (v.state l).cpu.external[x]? = (v.state k).cpu.external[x]?) :
    IrqFootprint v.real (v.cut k) (v.cut l) P := by
  refine ⟨s.mono ord,?_,fun x p out miss =>
    (s.ram l x p out).trans ((frame x p miss).trans (s.ram k x p out).symm)⟩
  intro j lo hi x low miss
  obtain ⟨i,b,e,li,hj⟩ := interval ord lo hi
  rw [s.succ] at hj
  by_cases before : j < v.hit i
  · exact (s.burst i).tick s.kernel j li before x low
  have same : j = v.hit i := by omega
  subst j
  rw [←s.succ i]
  exact ((s.agree (i+1)).low _ (by omega)).trans
    ((tick i b e x low miss).trans (s.hit_ram i x (outside_ist2 low)).symm)

theorem trail (h : Irq.Low.Sched.Trail v k l A) :
    IrqFlow v.real (v.cut k) (v.cut l) (fun x => A x.toNat) := by
  have ord := Irq.Low.Sched.Trail.order h
  exact ⟨s.footprint ord (Irq.Low.Sched.Trail.tick h) (Irq.Low.Sched.Trail.frame h),
    s.quiet_span ord (Irq.Low.Sched.Trail.quiet h)⟩

end Irq.Simulation
end JobChannel.HTTPS.Agent.Low
