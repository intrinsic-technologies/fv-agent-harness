import Harness.Proofs.IrqPipe
import Harness.Proofs.IrqCuts
import Harness.Proofs.IrqPipeJournal
import Harness.Proofs.IrqCoreFlow
import Harness.Proofs.IrqReleaseWalk

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Irq

open _root_.JobChannel.Harness JobChannel.CoreTransfer
open JobChannel.HTTPS.Agent.Pipes (Tape Clocked SameRing)
open JobChannel.HTTPS.Agent.Core (CPU Walk)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

abbrev relCut (v : View) (k i : Nat) := v.cut (k+i) - v.cut k
abbrev relHit (v : View) (k i : Nat) := v.hit (k+i) - v.cut k

noncomputable def expandedTape (v : View) (k : Nat) (log : Tape) : Tape :=
  expand (relHit v k) log

variable {v : View} {k n i : Nat} {log : Tape} {s : CPU} {signals : List Signal}

theorem Simulation.clock (sim : Simulation v) (k : Nat) : Clock (relCut v k) (relHit v k) := by
  constructor
  · exact Nat.sub_self _
  · exact fun j => Nat.sub_le_sub_right (sim.burst (k+j)).order _
  · intro j
    have := sim.mono (Nat.le_add_right k j)
    have := (sim.burst (k+j)).order
    unfold relCut relHit
    rw [← Nat.add_assoc,sim.succ]
    omega

theorem Simulation.relative (sim : Simulation v) (k i : Nat) :
    v.cut k + relCut v k i = v.cut (k+i) ∧
    v.cut k + relHit v k i = v.hit (k+i) := by
  have := sim.mono (Nat.le_add_right k i)
  have := (sim.burst (k+i)).order
  unfold relCut relHit
  omega

theorem Simulation.clocked (sim : Simulation v) (h : Pipes.Checked v k log n)
    (start : Open (v.real.state (v.cut k)).cpu.external) :
    Clocked v.real (v.cut k) (relCut v k) (relHit v k) (Pipes.slot v k)
      (Pipes.record v k) log n := by
  refine ⟨sim.clock k,start,fun _ => rfl,fun _ _ _ => rfl,?_,?_,?_,?_,?_,?_⟩
  · intro j _ d
    unfold JobChannel.HTTPS.Agent.Pipes.slot Pipes.slot
    rw [(sim.relative k j).2]
    exact SameRing.of_ram (fun x lo => sim.hit_ram _ x (outside_ist2 (by omega))) d
  · intro j _ d
    unfold JobChannel.HTTPS.Agent.Pipes.slot Pipes.slot
    rw [← (sim.clock k).next,(sim.relative k (j+1)).1]
    exact SameRing.of_ram (fun x lo => sim.ram _ x (.inl (by omega)) (outside_ist2 (by omega))) d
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
    exact sim.atHit _ (Pipes.Checked.privateSteps h j hj flag)

theorem Simulation.checked (sim : Simulation v) (h : Pipes.Checked v k log n)
    (start : Open (v.real.state (v.cut k)).cpu.external) :
    JobChannel.HTTPS.Agent.Pipes.Checked v.real (v.cut k) (expandedTape v k log) (relCut v k n) :=
  ((sim.clocked h start).checked n (Nat.le_refl n)).1

theorem Simulation.series (sim : Simulation v) (h : CompiledSeries v k log n)
    (start : Open (v.state k).cpu.external)
    (realStart : Open (v.real.state (v.cut k)).cpu.external) :
    JobChannel.HTTPS.Agent.Pipes.Checked v.real (v.cut k) (expandedTape v k log) (relCut v k n) :=
  sim.checked (CompiledSeries.checked h ⟨sim.kernel.booted⟩ start) realStart

theorem Simulation.receipt {t u : Nat} {root ret answer : Word} {d : Pipe}
    {evt : JobChannel.HTTPS.Agent.Pipes.Transfer}
    (sim : Simulation v) (prior : CompiledSeries v k log n)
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

end JobChannel.HTTPS.Agent.Low.Irq
