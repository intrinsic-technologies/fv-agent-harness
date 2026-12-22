import Harness.Proofs.IrqOracle
import Harness.Proofs.IrqProjection

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.IrqOracle

open X86 X86.Machine X86.Runtime Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Statement Kernel.Spec.World Harness.Spec.Runtime X86Proofs
open JobChannel.HTTPS.Agent.Device
open scoped X86.Machine.Hardware

variable {a b c : Oracle}

def Uniform (a : Oracle) := ∀ n : Nat, SameBits a (advance a n)

theorem Uniform.zero (h : ∀ i ≥ a.position, a.bits i = false) : Uniform a :=
  fun _ => SameBits.zero h (fun i hi => h i (Nat.le_trans (Nat.le_add_right _ _) hi))

theorem Uniform.exhausted {x : Nat} (lim : a.limit = some x) (pos : x ≤ a.position) :
    Uniform a :=
  fun _ => SameBits.exhausted lim lim pos (Nat.le_trans pos (Nat.le_add_right _ _))

theorem Uniform.empty : Uniform (Oracle.ofList []) := Uniform.exhausted rfl (Nat.le_refl _)

def Suffix (a b : Oracle) := ∃ n, b = advance a n

theorem Suffix.refl (a : Oracle) : Suffix a a := ⟨0,rfl⟩

theorem Suffix.trans (h : Suffix a b) (k : Suffix b c) : Suffix a c := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨i+j,by simp [advance,Nat.add_assoc]⟩

theorem Uniform.suffix (h : Uniform a) (k : Suffix a b) : SameBits a b := by
  obtain ⟨_,rfl⟩ := k
  exact h _

private def stepOracle (r : StepResult Uart.Bus) : Oracle :=
  match r with
  | .next t | .ended _ t | .failed _ t => t.oracle

private def after (r : PlatformStepResult) : PlatformState :=
  match r with
  | .next t _ | .halted t | .failed _ t => t

variable {L : LayoutConfig} {e : PlatformEnv} {r : KernelRun}

private theorem machineSuffix {sb : StaticPlatformBindings} (tsc : BitVec 64)
    (valid : IrqBindings L sb) (s : ICpu) (t : StepResult Uart.Bus)
    (run : letI := mkStepBindings sb tsc
      X86.Machine.step s = some t) :
    Suffix s.oracle (stepOracle t) := by
  letI := mkStepBindings sb tsc
  change X86.Machine.step s = some t at run
  unfold X86.Machine.step at run
  obtain ⟨⟨res,u⟩, action, rfl⟩ := Option.map_eq_some_iff.mp run
  have stable : PartialStable X86.Helpers.Step := Checked.X86.Helpers.Step L sb tsc valid
  obtain ⟨_,_,n,_,count,_⟩ := stable s (history s) (SameBits.refl _) res u action
  have eq : u.oracle = advance s.oracle n := congrArg History.oracle count
  refine ⟨n,?_⟩
  cases res with
  | ok => exact eq
  | error err => cases err <;> exact eq

theorem platformSuffix (ok : EnvValid L e) (s : PlatformState) :
    Suffix s.cpu.oracle (after (Platform.step e s)).cpu.oracle := by
  letI := mkStepBindings e.staticBindings s.tsc
  unfold Platform.step cpuStep Uart.runCpu
  dsimp only
  cases h : Uart.instruction s.cpu (e.uartStatus s.stepNum) with
  | none => exact .refl _
  | some t =>
    have one := machineSuffix (L := L) (sb := e.staticBindings) s.tsc ⟨ok.1,ok.2.2.1⟩
      {s.cpu with external := {ram := s.cpu.external, status := e.uartStatus s.stepNum}} t h
    cases t with
    | next _ | failed _ _ => exact one
    | ended flag _ => cases flag <;> exact one

theorem beforeOracle (r : KernelRun) (k : Nat) :
    (before r k).cpu.oracle = (r.state k).cpu.oracle := by
  rw [before_eq]
  cases r.signals k with
  | none => rfl
  | some signal => cases signal <;> rfl

theorem actualSuffix_between (r : KernelRun) {j k : Nat} (jk : j ≤ k) :
    Suffix (r.state j).cpu.oracle (r.state k).cpu.oracle := by
  induction jk with
  | refl => exact .refl _
  | @step k _ ih =>
    have one := platformSuffix r.boot.2.1 (before r k)
    rw [beforeOracle] at one
    have next : r.state (k+1) = after (Platform.step r.env (before r k)) := by
      change (runWith r.env r.signals r.initial (k+1)).1 = _
      rw [runWith_succ]
      change (match Platform.step r.env (before r k) with
        | .next b o => (b,(runWith r.env r.signals r.initial k).2 ++ [o])
        | .halted b | .failed _ b => (b,(runWith r.env r.signals r.initial k).2)).1 = _
      cases Platform.step r.env (before r k) <;> rfl
    rw [next]
    exact ih.trans one

theorem actualSuffix (r : KernelRun) (k : Nat) :
    Suffix r.initial.cpu.oracle (r.state k).cpu.oracle :=
  actualSuffix_between r (Nat.zero_le k)

private theorem order (c : Irq.Timeline r) (i : Nat) : c.cut 0 ≤ c.cut i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [c.succ]; exact Nat.le.step (Nat.le_trans ih (c.burst i).order)

theorem timelineSuffix_from (c : Irq.Timeline r) (i : Nat) :
    Suffix (r.state (c.cut 0)).cpu.oracle (c.state i).cpu.oracle := by
  exact actualSuffix_between r (Nat.le_trans (order c i) (c.burst i).order)

theorem sampled_same (c : Irq.Timeline r) (i : Nat) :
    SameBits (c.state i).cpu.oracle (before r (c.hit i)).cpu.oracle := by
  rw [beforeOracle]
  exact SameBits.refl _

theorem timelineSuffix (c : Irq.Timeline r) (i : Nat) :
    Suffix r.initial.cpu.oracle (c.state i).cpu.oracle :=
  (actualSuffix r _).trans (timelineSuffix_from c i)

theorem timeline_same_from (c : Irq.Timeline r)
    (fixed : Uniform (r.state (c.cut 0)).cpu.oracle) (i : Nat) :
    SameBits (c.state i).cpu.oracle (before r (c.hit i)).cpu.oracle := by
  rw [beforeOracle]
  exact (fixed.suffix (timelineSuffix_from c i)).symm.trans
    (fixed.suffix (actualSuffix_between r (Nat.le_trans (order c i) (c.burst i).order)))

theorem timeline_same (c : Irq.Timeline r) (fixed : Uniform r.initial.cpu.oracle) (i : Nat) :
    SameBits (c.state i).cpu.oracle (before r (c.hit i)).cpu.oracle := by
  rw [beforeOracle]
  exact (fixed.suffix (timelineSuffix c i)).symm.trans (fixed.suffix (actualSuffix r _))

end JobChannel.HTTPS.Agent.Low.IrqOracle
