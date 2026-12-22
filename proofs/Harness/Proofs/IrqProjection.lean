import Harness.Proofs.FamilyChoice
import Harness.Proofs.IrqSimulation

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

noncomputable section

namespace JobChannel.HTTPS.Agent.Low.Irq
open X86 X86.Machine Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Elf
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Harness.Spec.Runtime X86Proofs
open JobChannel.HTTPS.Agent.Device

variable {r : JobChannel.HTTPS.Agent.KernelRun} {x : Word} {j k : Nat}

theorem codeLow {b : UInt8} (h : ElfReadOnlyByte large.kernelBytes x b) :
    x.toNat < 0x1200000 := by
  obtain ⟨i,off,⟨hi,_⟩,size,rfl,_⟩ := h
  rw [kernelHeaders.count] at hi
  have bound : (parsePhdr large.kernelBytes i).pPaddr +
      (parsePhdr large.kernelBytes i).pFilesz ≤ 0x1200000 := by
    have ix : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases ix with rfl | rfl | rfl
    · rw [kernelHeaders.text]; decide
    · rw [kernelHeaders.ro]; decide
    · rw [kernelHeaders.data]; decide
  rw [BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left size _) bound)

private theorem off_async (off : ¬ (Boot.card r.world.deviceMac).writable x) :
    ¬ NicAsyncDmaMemory large r.world x :=
  fun dma => off (.inl dma)

private theorem burstOutside (burst : NmiBurst r j k)
    (frame : ¬ Ist2Frame x) (off : ¬ (Boot.card r.world.deviceMac).writable x) :
    (r.state k).cpu.external[x]? = (r.state j).cpu.external[x]? := by
  induction burst with
  | nil => rfl
  | cons pair _ ih => exact ih.trans (pair.outside x frame (off_async off))

theorem afterCpu {u : X86.State Ram}
    (cpu : (processor r.env (before r j)).1 = some (.next u)) :
    (r.state (j+1)).cpu = {u with external := (r.state (j+1)).cpu.external} := by
  have st := cpuNext cpu
  unfold Platform.step at st
  unfold processor at cpu
  dsimp only at st
  rw [cpu] at st
  have retired {b : PlatformState} {o : StepObs} {rd : List PortReadEvent}
      {wr : List PortWriteEvent} {log : List Uart.Write}
      (h : retire r.env (before r j) u rd wr log = .next b o) :
      b.cpu = {u with external := b.cpu.external} := by
    unfold retire at h
    cases h
    rfl
  exact retired st

def refresh (c : Ena.Config) (prev now : Ram) : Ram :=
  (prev.filter fun a _ => !decide (c.writable a)) ∪ Nic.mask c now

theorem refresh_at (c : Ena.Config) (prev now : Ram) (x : Word) :
    (refresh c prev now)[x]? = if c.writable x then now[x]? else prev[x]? := by
  rw [refresh,Std.ExtHashMap.getElem?_union,Nic.mask_at,Std.ExtHashMap.getElem?_filter]
  simp only [Std.ExtHashMap.getKey_eq]
  by_cases h : c.writable x <;> cases prev[x]? <;> simp [h]

structure Timeline (r : JobChannel.HTTPS.Agent.KernelRun) where
  cut : Nat → Nat
  hit : Nat → Nat
  burst : ∀ i, NmiBurst r (cut i) (hit i)
  succ : ∀ i, cut (i+1) = hit i + 1

namespace Timeline
variable (c : Timeline r)

def sample (i : Nat) (t : X86.State Ram) : PlatformState :=
  let b := r.state (c.hit i)
  { b with cpu := { t with
    external := refresh (Boot.card r.world.deviceMac) t.external b.cpu.external
    oracle := b.cpu.oracle
    traceEventsRev := b.cpu.traceEventsRev
    Next_IP := b.cpu.Next_IP } }

def initialEvent : X86.Helpers.Asynchronous_Event_Type :=
  letI : Decidable (r.Covered (c.cut 0)) := by
    unfold Harness.Spec.Runtime.Run.Covered CoveredPrefix UserGap
    infer_instance
  if r.Covered (c.cut 0) then .No_Event else (r.state (c.cut 0)).cpu.Current_Event

theorem initial_clear (cov : r.Covered (c.cut 0)) : c.initialEvent = .No_Event := by
  unfold initialEvent
  exact ite_eq_left cov

theorem initial_gap (gap : ¬ r.Covered (c.cut 0)) :
    c.initialEvent = (r.state (c.cut 0)).cpu.Current_Event := by
  unfold initialEvent
  exact ite_eq_right gap

def cpu : Nat → X86.State Ram
  | 0 => {(r.state (c.cut 0)).cpu with Current_Event := c.initialEvent}
  | i+1 =>
    match (processor r.env (c.sample i (cpu i))).1 with
    | some (.next t) => t
    | _ => (r.state (c.cut (i+1))).cpu

def state (i : Nat) := c.sample i (c.cpu i)

theorem advance (i : Nat) (t : X86.State Ram)
    (step : (processor r.env (c.state i)).1 = some (.next t)) : c.cpu (i+1) = t := by
  unfold state at step
  rw [cpu,step]

def Local : Prop := ∀ i,
  r.Covered (c.hit i) →
  ResumesAs (c.state i).cpu (r.state (c.hit i)).cpu →
  (∀ x, ¬ Ist2Frame x → (r.state (c.hit i)).cpu.external[x]? = (c.state i).cpu.external[x]?) →
  c.state i ≠ before r (c.hit i) →
  CpuAgreement r.env (c.state i) (before r (c.hit i))

structure Aligned (i : Nat) : Prop where
  regs : ResumesAs (c.cpu i) (r.state (c.cut i)).cpu
  ram : ∀ x, ¬ Ist2Frame x → ¬ (Boot.card r.world.deviceMac).writable x →
    (r.state (c.cut i)).cpu.external[x]? = (c.cpu i).external[x]?

theorem align_zero : c.Aligned 0 := by
  refine ⟨?_,fun _ _ _ => rfl⟩
  simp only [cpu,ResumesAs,VectorFpRegsEq,SystemRegistersEq,and_self]

theorem alignedAtHit (i : Nat) (h : c.Aligned i) (x : Word) (off : ¬ Ist2Frame x) :
    (r.state (c.hit i)).cpu.external[x]? = (c.state i).cpu.external[x]? := by
  change _ = (refresh (Boot.card r.world.deviceMac) (c.cpu i).external (r.state (c.hit i)).cpu.external)[x]?
  rw [refresh_at]
  split
  · rfl
  · rename_i gap
    exact (burstOutside (c.burst i) off gap).trans (h.ram x off gap)

theorem mono {i j : Nat} (ij : i ≤ j) : c.cut i ≤ c.cut j := by
  induction ij with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rw [c.succ]
    exact Nat.le.step (Nat.le_trans ih (c.burst j).order)

theorem agreement (ok : c.Local) (i : Nat) (cov : r.Covered (c.hit i)) (h : c.Aligned i) :
    CpuAgreement r.env (c.state i) (before r (c.hit i)) := by
  by_cases same : c.state i = before r (c.hit i)
  · rw [same]; exact .refl _ _
  exact ok i cov (resumes_trans h.regs (c.burst i).resumes) (c.alignedAtHit i h) same

theorem aligned (o : ScheduledKernel r) (ok : c.Local) (i : Nat) (cov : r.Covered (c.cut i)) :
    c.Aligned i := by
  have same (i : Nat) (eq : c.cpu i = (r.state (c.cut i)).cpu) : c.Aligned i := by
    constructor
    · rw [eq]
      simp only [ResumesAs,VectorFpRegsEq,SystemRegistersEq,and_self]
    · intro x _ _; rw [eq]
  induction i with
  | zero => exact c.align_zero
  | succ i ih =>
    have covHitSucc : r.Covered (c.hit i + 1) := by rw [← c.succ]; exact cov
    have covHit : r.Covered (c.hit i) := covHitSucc.mono (Nat.le_succ _)
    have covPrev : r.Covered (c.cut i) := covHit.mono (c.burst i).order
    have ih := ih covPrev
    have idle (miss : ∀ t, (processor r.env (c.state i)).1 ≠ some (.next t)) :
        c.Aligned (i+1) := by
      apply same
      rw [cpu]
      change (match (processor r.env (c.state i)).1 with
        | some (.next t) => t
        | _ => (r.state (c.cut (i+1))).cpu) = _
      split
      · rename_i t h; exact (miss t h).elim
      · rfl
    by_cases success : ∃ t, (processor r.env (c.state i)).1 = some (.next t)
    · obtain ⟨t,step⟩ := success
      have run : processor r.env (c.state i) =
          (some (.next t),(processor r.env (c.state i)).2) := Prod.ext step rfl
      obtain ⟨u,actual,arch,bytes⟩ := (c.agreement ok i covHit ih).next t _ run
      have retired := afterCpu (r := r) (j := c.hit i) (u := u) (congrArg Prod.fst actual)
      constructor
      · rw [c.advance i t step,c.succ,retired]; exact arch
      · intro x off dev
        rw [c.advance i t step,c.succ]
        exact (JobChannel.HTTPS.Agent.Device.outside o.booted covHit
          (v := u) (congrArg Prod.fst actual) dev).trans (bytes x off)
    · exact idle fun t step => success ⟨t,step⟩

theorem coverage (o : ScheduledKernel r) (ok : c.Local) (i : Nat) (t : X86.State Ram)
    (step : (processor r.env (c.state i)).1 = some (.next t)) (cov : r.Covered (c.cut i)) :
    r.Covered (c.cut (i+1)) := by
  have covHit : r.Covered (c.hit i) := (c.burst i).covered cov
  obtain ⟨u,actual,_,_⟩ := (c.agreement ok i covHit (c.aligned o ok i cov)).next t _
    (Prod.ext step (Eq.refl (processor r.env (c.state i)).2))
  rw [c.succ]
  refine covered_succ_iff.mpr ⟨covHit,fun gap => gap.not_retires ?_⟩
  exact ⟨_,_,cpuNext (r := r) (n := c.hit i) (v := u) (congrArg Prod.fst actual)⟩

def view (o : ScheduledKernel r) (ok : c.Local) : View where
  real := r
  cut := c.cut
  hit := c.hit
  state := c.state
  Covered := fun i => r.Covered (c.cut i)
  cfg i := cfg_fixed r (c.hit i)
  code proof i cov := by
    intro x b hx
    rw [←c.alignedAtHit i (c.aligned o ok i cov) x (outside_ist2 (codeLow hx))]
    exact image proof r _ ((c.burst i).covered cov) x b hx
  step i t step := by
    refine ⟨?_,?_,c.coverage o ok i t step⟩
    · unfold state sample
      rw [c.advance i t step]
    · intro x off
      change (refresh (Boot.card r.world.deviceMac) (c.cpu (i+1)).external (r.state (c.hit (i+1))).cpu.external)[x]? = _
      rw [refresh_at,ite_eq_right off,c.advance i t step]

end Timeline
end JobChannel.HTTPS.Agent.Low.Irq
