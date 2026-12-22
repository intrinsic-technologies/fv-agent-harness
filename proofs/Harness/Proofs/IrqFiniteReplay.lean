import Harness.Proofs.IrqFiniteSimulation
import Harness.Proofs.IrqPipeReplay

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Irq

open _root_.JobChannel.Harness JobChannel.CoreTransfer
open JobChannel.HTTPS.Agent.Pipes (Tape Clocked SameRing)
open JobChannel.HTTPS.Agent.Core (CPU Walk)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {v : View} {k n i : Nat} {log : Tape} {s : CPU} {signals : List Signal}

theorem FiniteSimulation.clock {b : Nat} (sim : FiniteSimulation v b) (k : Nat) : Clock (relCut v k) (relHit v k) := by
  constructor
  · exact Nat.sub_self _
  · exact fun j => Nat.sub_le_sub_right (sim.burst (k+j)).order _
  · intro j
    have := sim.mono (Nat.le_add_right k j)
    have := (sim.burst (k+j)).order
    unfold relCut relHit
    rw [← Nat.add_assoc,sim.succ]
    omega

theorem FiniteSimulation.relative {b : Nat} (sim : FiniteSimulation v b) (k i : Nat) :
    v.cut k + relCut v k i = v.cut (k+i) ∧
    v.cut k + relHit v k i = v.hit (k+i) := by
  have := sim.mono (Nat.le_add_right k i)
  have := (sim.burst (k+i)).order
  unfold relCut relHit
  omega

theorem FiniteSimulation.clocked (sim : FiniteSimulation v (k+n)) (h : Pipes.Checked v k log n)
    (start : Open (v.real.state (v.cut k)).cpu.external) :
    Clocked v.real (v.cut k) (relCut v k) (relHit v k) (Pipes.slot v k)
      (Pipes.record v k) log n := by
  refine ⟨sim.clock k,start,fun _ => rfl,fun _ _ _ => rfl,?_,?_,?_,?_,?_,?_⟩
  · intro j hj d
    unfold JobChannel.HTTPS.Agent.Pipes.slot Pipes.slot
    rw [(sim.relative k j).2]
    exact SameRing.of_ram (fun x lo => sim.hit_ram (k+j) (by omega) x (outside_ist2 (by omega))) d
  · intro j hj d
    unfold JobChannel.HTTPS.Agent.Pipes.slot Pipes.slot
    rw [← (sim.clock k).next,(sim.relative k (j+1)).1]
    exact SameRing.of_ram (fun x lo => sim.ram (k+(j+1)) (by omega) x (.inl (by omega)) (outside_ist2 (by omega))) d
  · intro j _ t lo hi
    have e := sim.relative k j
    have a : v.cut (k+j) ≤ v.cut k + t := by omega
    have b : v.cut k + t < v.hit (k+j) := by omega
    exact ⟨fun x low => (sim.burst (k+j)).tick sim.kernel _ a b x (by omega),
      sim.padding _ _ a b⟩
  · exact Pipes.Frames.keep (Pipes.Checked.frames h)
  · exact Pipes.Checked.effect h
  · intro j hj flag
    rw [(sim.relative k j).2]
    exact sim.atHit (k+j) (by omega) (Pipes.Checked.privateSteps h j hj flag)

theorem FiniteSimulation.checked (sim : FiniteSimulation v (k+n)) (h : Pipes.Checked v k log n)
    (start : Open (v.real.state (v.cut k)).cpu.external) :
    JobChannel.HTTPS.Agent.Pipes.Checked v.real (v.cut k) (expandedTape v k log) (relCut v k n) :=
  ((sim.clocked h start).checked n (Nat.le_refl n)).1

theorem FiniteSimulation.histories (sim : FiniteSimulation v (k+n)) (h : Pipes.Checked v k log n)
    (start : Open (v.real.state (v.cut k)).cpu.external) (le : i ≤ n) (d : Pipe) :
    JobChannel.HTTPS.Agent.Pipes.record v.real (v.cut k) (relCut v k i) d =
      Pipes.record v k i d :=
  ((sim.clocked h start).checked i le).2 d

theorem FiniteSimulation.series (sim : FiniteSimulation v (k+n)) (h : CompiledSeries v k log n)
    (start : Open (v.state k).cpu.external)
    (realStart : Open (v.real.state (v.cut k)).cpu.external) :
    JobChannel.HTTPS.Agent.Pipes.Checked v.real (v.cut k) (expandedTape v k log) (relCut v k n) :=
  sim.checked (CompiledSeries.checked h ⟨sim.kernel.booted⟩ start) realStart

theorem FiniteSimulation.receipt {t u : Nat} {root ret answer : Word} {d : Pipe}
    {evt : JobChannel.HTTPS.Agent.Pipes.Transfer}
    (sim : FiniteSimulation v (k+u)) (prior : CompiledSeries v k log n)
    (h : Pipes.Receipt v k n t u root ret answer d evt)
    (rows : SingleTape log n t u evt) (start : Open (v.state k).cpu.external)
    (realStart : Open (v.real.state (v.cut k)).cpu.external) :
    JobChannel.HTTPS.Agent.Pipes.Checked v.real (v.cut k) (expandedTape v k log) (relCut v k u) ∧
    SingleTape (expandedTape v k log) (relCut v k n) (relHit v k t) (relCut v k u) evt ∧
    ∀ e, JobChannel.HTTPS.Agent.Pipes.sent v.real (v.cut k) (relCut v k u) e =
      JobChannel.HTTPS.Agent.Pipes.sent v.real (v.cut k) (relCut v k n) e ++ evt.out e ∧
      JobChannel.HTTPS.Agent.Pipes.taken v.real (v.cut k) (relCut v k u) e =
      JobChannel.HTTPS.Agent.Pipes.taken v.real (v.cut k) (relCut v k n) e ++ evt.incoming e := by
  have step := Pipes.Receipt.single h ⟨sim.kernel.booted⟩
  have tape := (sim.clock k).single rows
  have checked := sim.series (CompiledSeries.single prior (fun _ => step) rows) start realStart
  have a := Pipes.Occurs.order (Pipes.Single.event step)
  have b := Pipes.Waits.order (Pipes.Single.tail step)
  exact ⟨checked,tape,checked.singleDelta tape
    (Nat.le_trans ((sim.clock k).mono a) ((sim.clock k).order _)) ((sim.clock k).earlier b)⟩

theorem FiniteSimulation.replay (sim : FiniteSimulation v (k+n)) (h : CompiledWalk v k log n 0 s signals)
    (start : Open (v.state k).cpu.external)
    (realStart : Open (v.real.state (v.cut k)).cpu.external) :
    JobChannel.HTTPS.Agent.Pipes.Checked v.real (v.cut k) (expandedTape v k log) (v.cut (k+n) - v.cut k) ∧
      Walk (expandedTape v k log) (v.cut (k+n) - v.cut k) 0 s signals :=
  ⟨sim.checked (CompiledWalk.checked_irq h start) realStart,
    (sim.clock k).replay (CompiledWalk.toWalk h)⟩

end JobChannel.HTTPS.Agent.Low.Irq

namespace JobChannel.HTTPS.Agent.Low
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Pipes (actor HoldsBytes)
open Transfer (userAt homeOf)

namespace Irq.FiniteSimulation
variable {v : View} {a z k n t i j pub cut : Nat} {slot : Fin 16} {pc value : Word}
  {d : Pipe} {buf : Word} {data : List UInt8} {closing : Bool} {tf : Nat → Word}

end Irq.FiniteSimulation
end JobChannel.HTTPS.Agent.Low
