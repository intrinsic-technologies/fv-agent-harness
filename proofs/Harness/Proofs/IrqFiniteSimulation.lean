import Harness.Proofs.IrqPhysical

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Irq
open X86 X86.Machine Kernel.Spec Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Harness.Spec.Runtime X86Proofs
open JobChannel.HTTPS.Agent.Device
open IrqMemory Channel
open Sched (M)
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Protected)

variable {v : View} {n m k : Nat}
  {root ret sp ans : Word} {P : Word → Prop} {A : Nat → Prop}

structure FiniteSimulation (v : View) (n : Nat) : Prop where
  kernel : ScheduledKernel v.real
  burst : ∀ i, NmiBurst v.real (v.cut i) (v.hit i)
  succ : ∀ i, v.cut (i+1) = v.hit i + 1
  resume : ∀ i ≤ n, ResumesAs (v.state i).cpu (v.real.state (v.cut i)).cpu
  covered : ∀ i, v.Covered i → v.real.Covered (v.cut i)
  hit_ram : ∀ i ≤ n, ∀ (x : Word), ¬ Ist2Frame x →
    (v.real.state (v.hit i)).cpu.external[x]? = (v.state i).cpu.external[x]?
  nic : ∀ i, (v.state i).nic = (v.real.state (v.hit i)).nic
  tsc : ∀ i, (v.state i).tsc = (v.real.state (v.hit i)).tsc
  index : ∀ i, (v.state i).stepNum = (v.real.state (v.hit i)).stepNum
  cursor : ∀ i, (v.state i).rxCursor = (v.real.state (v.hit i)).rxCursor
  cpu : ∀ i < n, CpuAgreement v.env (v.state i) (before v.real (v.hit i))
  padding : ∀ i j, v.cut i ≤ j → j < v.hit i → NoIssue v.real j

namespace FiniteSimulation

theorem «prefix» (s : FiniteSimulation v n) (h : m ≤ n) : FiniteSimulation v m :=
  ⟨s.kernel,s.burst,s.succ,fun i le => s.resume i (Nat.le_trans le h),s.covered,
    fun i le => s.hit_ram i (Nat.le_trans le h),s.nic,s.tsc,s.index,s.cursor,
    fun i lt => s.cpu i (Nat.lt_of_lt_of_le lt h),s.padding⟩

theorem ram (h : FiniteSimulation v n) (i : Nat) (le : i ≤ n) (x : Word) (prot : Direct.Protected x)
    (off : ¬ Ist2Frame x) :
    (v.real.state (v.cut i)).cpu.external[x]? = (v.state i).cpu.external[x]? :=
  ((h.burst i).ram x prot off).symm.trans (h.hit_ram i le x off)

theorem hit_resume (h : FiniteSimulation v n) (i : Nat) (le : i ≤ n) :
    ResumesAs (v.state i).cpu (v.real.state (v.hit i)).cpu :=
  resumes_trans (h.resume i le) (h.burst i).resumes

theorem mono (h : FiniteSimulation v n) {i j : Nat} (ij : i ≤ j) : v.cut i ≤ v.cut j := by
  induction ij with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rw [h.succ]
    exact Nat.le.step (Nat.le_trans ih (h.burst j).order)

theorem atHit (h : FiniteSimulation v n) (i : Nat) (within : i < n) (q : Irq.Low.NoIssue v i) :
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
    exact (h.hit_ram i (Nat.le_of_lt within) _ (device_off hx)).symm
  let mon := {m with used := (Irq.Device.serial v i).length}
  have step := q.driven (m := mon) (action := action) ⟨dev,rfl⟩ env empty count
  obtain ⟨io,mem⟩ := (h.cpu i within).outputs
  refine ⟨env,?_,step.count.trans io⟩
  intro out eq x hit
  obtain ⟨u,hu,same⟩ := mem out eq
  refine (step.cpu u hu x hit).trans (same x ?_).symm
  rw [cfg] at hit
  exact device_off hit

theorem quiet (h : FiniteSimulation v n) (i : Nat) (within : i < n) (q : Irq.Low.NoIssue v i)
    (j : Nat) (lo : v.cut i ≤ j) (hi : j < v.cut (i+1)) : NoIssue v.real j := by
  rw [h.succ] at hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
  · exact h.padding i j lo lt
  · exact h.atHit i within q

variable (s : FiniteSimulation v n)
include s

theorem agree (i : Nat) (le : i ≤ n) : Agree (M v.real (v.cut i)) (v.state i).cpu.external :=
  fun x p o => s.ram i le x p (by unfold Ist2Frame; omega)

theorem registers (i : Nat) (le : i ≤ n) (j : BitVec 5) :
    irqReg v.real (v.cut i) j = reg (Irq.Low.stage v i) j := by
  unfold irqReg
  rw [(s.resume i le).2.2.1]
  rfl

theorem policyAt (i : Nat) (le : i ≤ n) :
    GlobalConfinement (M v.real (v.cut i)) ↔ GlobalConfinement (v.state i).cpu.external :=
  ⟨(s.agree i le).symm.global,(s.agree i le).global⟩

theorem reached (h : Irq.Low.Reached v n root ret) : IrqReached v.real (v.cut n) root ret := by
  letI := Irq.Low.binding v n
  obtain ⟨ring,pc,_,_,_,_,_,_,_,_,_,ctrl⟩ := s.resume n (Nat.le_refl _)
  have cov := s.covered n h.covered
  exact ⟨cov,ring.trans h.ready.kernel,pc.trans h.pc,ctrl.2.1.trans h.ready.cr3eq,
    image s.kernel.booted.confinement v.real _ cov⟩

theorem quiet_span (ord : k ≤ n) (quiet : ∀ i, k ≤ i → i < n → Irq.Low.NoIssue v i) :
    ∀ j, v.cut k ≤ j → j < v.cut n → NoIssue v.real j := by
  intro j lo hi
  obtain ⟨i,b,e,li,hj⟩ := Simulation.interval ord lo hi
  exact s.quiet i e (quiet i b e) j li hj

theorem saved (ord : k ≤ n) {j : BitVec 5}
    (eq : reg (Irq.Low.stage v n) j = reg (Irq.Low.stage v k) j) :
    irqReg v.real (v.cut n) j = irqReg v.real (v.cut k) j :=
  (s.registers n (Nat.le_refl _) j).trans (eq.trans (s.registers k ord j).symm)

theorem footprint (ord : k ≤ n)
    (tick : ∀ i, k ≤ i → i < n → ∀ x : Word, x.toNat < 0x1200000 → ¬ P x →
      (v.state (i+1)).cpu.external[x]? = (v.state i).cpu.external[x]?)
    (frame : ∀ x, Protected x → ¬ P x →
      (v.state n).cpu.external[x]? = (v.state k).cpu.external[x]?) :
    IrqFootprint v.real (v.cut k) (v.cut n) P := by
  refine ⟨s.mono ord,?_,fun x p out miss =>
    (s.ram n (Nat.le_refl _) x p out).trans ((frame x p miss).trans (s.ram k ord x p out).symm)⟩
  intro j lo hi x low miss
  obtain ⟨i,b,e,li,hj⟩ := Simulation.interval ord lo hi
  rw [s.succ] at hj
  by_cases before : j < v.hit i
  · exact (s.burst i).tick s.kernel j li before x low
  have same : j = v.hit i := by omega
  subst j
  rw [←s.succ i]
  exact ((s.agree (i+1) e).low _ (by omega)).trans
    ((tick i b e x low miss).trans (s.hit_ram i (Nat.le_of_lt e) x (outside_ist2 low)).symm)

theorem flow (h : Irq.Low.Direct.Flow v k n P) : IrqFlow v.real (v.cut k) (v.cut n) P := by
  have ord := Irq.Low.Direct.Flow.order h
  exact ⟨s.footprint ord (Irq.Low.Direct.Flow.tick h) (Irq.Low.Direct.Flow.frame h),
    s.quiet_span ord (Irq.Low.Direct.Flow.quiet h)⟩

theorem trail (h : Irq.Low.Sched.Trail v k n A) :
    IrqFlow v.real (v.cut k) (v.cut n) (fun x => A x.toNat) := by
  have ord := Irq.Low.Sched.Trail.order h
  exact ⟨s.footprint ord (Irq.Low.Sched.Trail.tick h) (Irq.Low.Sched.Trail.frame h),
    s.quiet_span ord (Irq.Low.Sched.Trail.quiet h)⟩

theorem abiReturn (h : Irq.Low.ElfExec.AbiReturn v k n root ret sp A) :
    IrqAbiReturn v.real (v.cut k) (v.cut n) root ret sp (fun x => A x.toNat) :=
  ⟨s.reached (Irq.Low.ElfExec.AbiReturn.dest h),
    (s.registers n (Nat.le_refl _) 4).trans (Irq.Low.ElfExec.AbiReturn.ptr h),
    fun j cal ne => s.saved (Irq.Low.Sched.Trail.order (Irq.Low.ElfExec.AbiReturn.trail h))
      (Irq.Low.ElfExec.AbiReturn.keep h j cal ne),
    s.trail (Irq.Low.ElfExec.AbiReturn.trail h)⟩

theorem syscallResult (h : Irq.Low.Channel.SyscallResult v k n root ret sp ans P) :
    IrqSyscallResult v.real (v.cut k) (v.cut n) root ret sp ans P := by
  have f := Irq.Low.Channel.SyscallResult.flow h
  have ord := Irq.Low.Direct.Flow.order f
  refine ⟨⟨s.reached (Irq.Low.Channel.SyscallResult.dest h),
    (s.registers n (Nat.le_refl _) 4).trans (Irq.Low.Channel.SyscallResult.rsp h),
    fun j cal ne => s.saved ord (Irq.Low.Channel.SyscallResult.callee h j cal ne),
    s.flow f⟩,(s.registers n (Nat.le_refl _) 0).trans (Irq.Low.Channel.SyscallResult.rax h),?_⟩
  intro x p out alive
  unfold M at alive ⊢
  rw [s.ram n (Nat.le_refl _) x p out]
  rw [s.ram k ord x p out] at alive
  exact Irq.Low.Direct.Flow.live f x p alive

end FiniteSimulation
end JobChannel.HTTPS.Agent.Low.Irq
