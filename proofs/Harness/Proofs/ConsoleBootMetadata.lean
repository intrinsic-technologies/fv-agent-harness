import Harness.Spec.Platform.Schedule
import Harness.Proofs.ServiceLaunchAtEntry
import Harness.Spec.Agent.Device

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.Device
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement

variable {e : PlatformEnv} {s t : PlatformState} {o : StepObs} {r : KernelRun} {n k : Nat}

private theorem log_eq {v : X86.State Ram} {rd : List PortReadEvent}
    {wr : List PortWriteEvent} {log : List Uart.Write}
    (step : retire e s v rd wr log = .next t o) : o.uartWrites = log := by
  unfold retire at step
  cases step
  rfl

theorem prints_eq (step : Platform.step e s = .next t o) :
    prints e s = o.uartWrites.length := by
  unfold Platform.step at step
  unfold prints processor
  dsimp only at step ⊢
  cases raw : (processor e s).1 with
  | none =>
    unfold processor at raw
    simp only [raw] at step
    contradiction
  | some result =>
    unfold processor at raw
    simp only [raw] at step ⊢
    cases result with
    | next v => rw [log_eq step]
    | ended flag v => cases flag <;> contradiction
    | failed _ _ => contradiction

variable {x : Report}

theorem Report.Selected.fits (kernel : Kernel) (selected : x.Selected r n) (covered : r.Covered n) : x.Fits r n := by
  by_cases silent : serial r n = []
  · unfold Fits
    rw [silent]
    exact List.nil_prefix
  obtain ⟨j,lt,hv,online,count,pc,mode,number,_,status,cpuid,pre⟩ :=
    (kernel.egress.bootConsole.2 _ _ _ r.boot r.signals n covered).2.1 silent
  obtain ⟨publicHV,publicStatus,num⟩ := selected j lt pc mode
  obtain ⟨regs,read,bit⟩ := cpuid (r.state j).cpu 0
  have hbit := bit.symm.trans (publicHV regs read)
  have here : PublishedStatus r.state r.obs j online := status
  have same : online = x.online := by
    exact Bool.eq_iff_iff.mpr (here.2.trans publicStatus.2.symm)
  unfold Fits data
  rw [← hbit,← same,← (number.trans num)]
  exact pre

end JobChannel.HTTPS.Agent.Device
