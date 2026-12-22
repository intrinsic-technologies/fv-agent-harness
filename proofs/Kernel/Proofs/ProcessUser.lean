import Kernel.Spec.Guarantees.ProcessView.Steps
import Kernel.Spec.Guarantees.Configured

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace Kernel.Proofs.ProcessUser
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Guarantees.Definitions

variable {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {k : Nat} {w : InitialWorld} {i : Slot}

private theorem cpu_of_retired {m : Ram} {x : PlatformState}
    (h : retiredMemory e x = some m) :
    letI : Bindings := mkStepBindings e.staticBindings x.tsc
    ∃ cpu uart, cpuStep e x = (some (.next cpu),uart) ∧ cpu.external = m := by
  letI : Bindings := mkStepBindings e.staticBindings x.tsc
  unfold retiredMemory at h
  dsimp only at h ⊢
  cases eq : cpuStep e x with
  | mk result uart =>
    rw [eq] at h
    cases result with
    | none => contradiction
    | some step =>
      cases step with
      | next cpu => exact ⟨cpu,uart,rfl,Option.some.inj h⟩
      | _ => contradiction

private theorem retire_of_cpu {cpu : X86.State Ram} {uart : List Uart.Write}
    (h : let x := steppedWith e sig b k
         letI : Bindings := mkStepBindings e.staticBindings x.tsc
         cpuStep e x = (some (.next cpu),uart)) :
    {cpu with external := (traceWith e sig b (k+1)).cpu.external} =
      (traceWith e sig b (k+1)).cpu ∧ (obsWith e sig b k).uartWrites = uart := by
  let x := raiseSignal (sig k) (runWith e sig b k).1
  letI : Bindings := mkStepBindings e.staticBindings x.tsc
  change cpuStep e x = (some (.next cpu),uart) at h
  change {cpu with external := (runWith e sig b (k+1)).1.cpu.external} =
    (runWith e sig b (k+1)).1.cpu ∧
    (match Platform.step e x with | .next _ obs => obs | _ => {}).uartWrites = uart
  rw [runWith_succ]
  dsimp only
  unfold Platform.step
  dsimp only
  unfold x at h
  dsimp only [x]
  rw [h]
  exact ⟨rfl,rfl⟩

theorem userStep {d : Destination}
    (conf : ConfinementGuarantee (configured d) d)
    (egress : EgressGuarantee (configured d) d KernelLinkMap.pinned.adoptedMacAddr)
    (boot : Booted (configured d) w e b)
    (covered : CoveredPrefix e sig b (k+1)) (u : User (traceWith e sig b) k i) :
    UserStep e sig (traceWith e sig b) i k := by
  have c := conf.confinement.ring3Step w e sig b boot k i covered u.1 u.2
  obtain ⟨_,m,retired,_,_,_,ram,away,_⟩ := c.2.1
  obtain ⟨cpu,uart,h,eq⟩ := cpu_of_retired retired
  obtain ⟨out,log⟩ := retire_of_cpu (e := e) (sig := sig) (b := b) (k := k) (cpu := cpu)
    (uart := uart) h
  have console := egress.bootConsole.2 w e b boot sig k (covered.mono (Nat.le_succ _))
  have quiet : uart = [] := by
    rw [← log]
    exact Classical.byContradiction fun loud =>
      (console.1 covered loud).2 k (Nat.le_refl _) u.1
  rw [quiet] at h
  refine ⟨cpu,h,out,?_⟩
  intro p hp
  rw [eq,ram]
  apply Ena.replayWrites_untouched
  intro a ha value
  apply (away a ha).2.2.1 i
  rw [value]
  exact hp

end Kernel.Proofs.ProcessUser
