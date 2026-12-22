import Harness.Proofs.IrqView
import Harness.Proofs.IrqCore

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Irq
open X86 X86.Machine Kernel.Spec Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Harness.Spec.Runtime X86Proofs
open JobChannel.HTTPS.Agent.Device

structure CpuAgreement (e : PlatformEnv) (s t : PlatformState) : Prop where
  next : ∀ a log, processor e s = (some (.next a),log) →
    ∃ b, processor e t = (some (.next b),log) ∧ ResumesAs a b ∧
      ∀ x, ¬ Ist2Frame x → b.external[x]? = a.external[x]?
  stopped : memory e s = none → memory e t = none

variable {e : PlatformEnv} {s t : PlatformState} {x : Word} {v : View}

theorem CpuAgreement.refl (e : PlatformEnv) (s : PlatformState) : CpuAgreement e s s := by
  refine ⟨fun a _ step => ⟨a,step,?_,fun _ _ => rfl⟩,id⟩
  simp only [ResumesAs,VectorFpRegsEq,SystemRegistersEq,and_self]

theorem CpuAgreement.outputs (a : CpuAgreement e s t) :
    prints e s = prints e t ∧
      ∀ m, memory e t = some m → ∃ u, memory e s = some u ∧
        ∀ x, ¬ Ist2Frame x → m[x]? = u[x]? := by
  by_cases h : memory e s = none
  · have silent {b : PlatformState} (z : memory e b = none) : prints e b = 0 := by
      unfold memory at z
      unfold prints
      split <;> simp_all only [reduceCtorEq]
    exact ⟨(silent h).trans (silent (a.stopped h)).symm,
      fun _ eq => by rw [a.stopped h] at eq; contradiction⟩
  obtain ⟨z,log,eq⟩ : ∃ z log, processor e s = (some (.next z),log) := by
    unfold memory at h
    cases hx : processor e s with
    | mk res log =>
      rw [hx] at h
      cases res with
      | none => exact False.elim (h rfl)
      | some res =>
        cases res with
        | next z => exact ⟨_,_,rfl⟩
        | failed _ _ | ended _ _ => exact False.elim (h rfl)
  obtain ⟨u,step,_,ram⟩ := a.next _ _ eq
  unfold prints memory
  rw [step,eq]
  exact ⟨rfl,fun _ hx => ⟨_,rfl,by cases hx; exact ram⟩⟩

structure Simulation (v : View) : Prop where
  kernel : ScheduledKernel v.real
  burst : ∀ i, NmiBurst v.real (v.cut i) (v.hit i)
  succ : ∀ i, v.cut (i+1) = v.hit i + 1
  resume : ∀ i, ResumesAs (v.state i).cpu (v.real.state (v.cut i)).cpu
  covered : ∀ i, v.Covered i → v.real.Covered (v.cut i)
  hit_ram : ∀ i (x : Word), ¬ Ist2Frame x →
    (v.real.state (v.hit i)).cpu.external[x]? = (v.state i).cpu.external[x]?
  nic : ∀ i, (v.state i).nic = (v.real.state (v.hit i)).nic
  tsc : ∀ i, (v.state i).tsc = (v.real.state (v.hit i)).tsc
  index : ∀ i, (v.state i).stepNum = (v.real.state (v.hit i)).stepNum
  cursor : ∀ i, (v.state i).rxCursor = (v.real.state (v.hit i)).rxCursor
  cpu : ∀ i, CpuAgreement v.env (v.state i) (before v.real (v.hit i))
  padding : ∀ i j, v.cut i ≤ j → j < v.hit i → NoIssue v.real j

theorem Simulation.ram (h : Simulation v) (i : Nat) (x : Word) (prot : Direct.Protected x)
    (off : ¬ Ist2Frame x) :
    (v.real.state (v.cut i)).cpu.external[x]? = (v.state i).cpu.external[x]? :=
  ((h.burst i).ram x prot off).symm.trans (h.hit_ram i x off)

theorem Simulation.hit_resume (h : Simulation v) (i : Nat) :
    ResumesAs (v.state i).cpu (v.real.state (v.hit i)).cpu :=
  resumes_trans (h.resume i) (h.burst i).resumes

theorem Simulation.mono (h : Simulation v) {i j : Nat} (ij : i ≤ j) : v.cut i ≤ v.cut j := by
  induction ij with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rw [h.succ]
    exact Nat.le.step (Nat.le_trans ih (h.burst j).order)

theorem device_off {mac : PacketFilter.MacAddr} (w : (Boot.card mac).writable x) :
    ¬ Ist2Frame x := stack_outside_ist2 (Nat.le_trans (by decide) (Boot.siteBounds w).1)

theorem Simulation.atHit (h : Simulation v) (i : Nat) (q : Irq.Low.NoIssue v i) :
    NoIssue v.real (v.hit i) := by
  constructor
  intro σ m action sync env empty count
  have cfg : m.bus.cfg = Boot.card v.real.world.deviceMac :=
    (congrArg NicState.cfg sync.device.nic.symm).trans (cfg_fixed _ _)
  have dev : Attached (v.state i) m.bus := by
    refine ⟨(h.nic i).trans sync.device.nic,(h.index i).trans sync.device.index,
      (h.cursor i).trans sync.device.cursor,?_⟩
    refine Eq.trans (Nic.mask_eq.mpr ?_) sync.device.ram
    intro x hx
    rw [cfg] at hx
    exact (h.hit_ram _ _ (device_off hx)).symm
  let mon := {m with used := (Irq.Device.serial v i).length}
  have step := q.driven (m := mon) (action := action) ⟨dev,rfl⟩ env empty count
  obtain ⟨io,mem⟩ := (h.cpu i).outputs
  refine ⟨env,?_,step.count.trans io⟩
  intro out eq x hit
  obtain ⟨u,hu,same⟩ := mem out eq
  refine (step.cpu u hu x hit).trans (same x ?_).symm
  rw [cfg] at hit
  exact device_off hit

theorem Simulation.quiet (h : Simulation v) (i : Nat) (q : Irq.Low.NoIssue v i)
    (j : Nat) (lo : v.cut i ≤ j) (hi : j < v.cut (i+1)) : NoIssue v.real j := by
  rw [h.succ] at hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
  · exact h.padding i j lo lt
  · exact h.atHit i q

end JobChannel.HTTPS.Agent.Low.Irq
