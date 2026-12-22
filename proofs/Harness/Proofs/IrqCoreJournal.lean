import Harness.Proofs.IrqCorePoll
import Harness.Proofs.IrqCore

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device
open scoped X86.Machine.Hardware
variable {r : KernelRun} {k : Nat}

theorem IrqLatch.step {L : LayoutConfig} {sb : StaticPlatformBindings}
    (tsc : Word) (valid : IrqLatch.IrqBindings L sb) {s t : Cpu}
    (run : letI := mkStepBindings sb tsc
           X86.Machine.step s = some (.next t)) :
    IrqLatch.Effect s t := by
  letI := mkStepBindings sb tsc
  change X86.Machine.step s = some (.next t) at run
  unfold X86.Machine.step at run
  obtain ⟨⟨result,u⟩,h,eq⟩ := Option.map_eq_some_iff.mp run
  cases result with
  | ok =>
    cases eq
    exact IrqLatch.Checked.X86.Helpers.Step L sb tsc valid _ _ _ h
  | error err => cases err <;> cases eq

structure JournalStep (r : KernelRun) (k : Nat) : Prop where
  event : (r.state (k+1)).cpu.Current_Event = .NMI_Event →
    (before r k).cpu.Current_Event = .NMI_Event
  taken : Delivered r k → (before r k).cpu.Current_Event = .NMI_Event ∧
    (r.state (k+1)).cpu.Current_Event ≠ .NMI_Event
  memory : ∀ m, Device.memory r.env (before r k) = some m →
    ∀ x : Word, (∀ v, (x,v) ∉ storesAt r.env (before r k)) → m[x]? = (r.state k).cpu.external[x]?
  frame : ∀ x : Word, Direct.Protected x → (∀ v, (x,v) ∉ storesAt r.env (before r k)) →
    (r.state (k+1)).cpu.external[x]? = (r.state k).cpu.external[x]?
  live : ∀ x : Word, Direct.Protected x → ((r.state k).cpu.external[x]?).isSome →
    ((r.state (k+1)).cpu.external[x]?).isSome

theorem ScheduledKernel.journal (o : ScheduledKernel r) (cov : r.Covered (k+1)) :
    JournalStep r k := by
  letI := binding r k
  have step := Device.scheduled o.booted r k cov
  obtain ⟨t,run⟩ := (next_iff_raw r.env (before r k)).mp ⟨_,_,step⟩
  have eff : IrqLatch.Effect (stage r k) t :=
    IrqLatch.step (L := large.layout) (sb := r.env.staticBindings) (before r k).tsc
      ⟨r.boot.2.1.1,r.boot.2.1.2.2.1⟩ run
  have log : storesAt r.env (before r k) = t.external.storesRev.reverse := by
    unfold storesAt Uart.stores
    rw [run]
  have cpu : (processor r.env (before r k)).1 = some (.next (raw t)) := by
    unfold processor cpuStep Uart.runCpu
    rw [run]
    rfl
  have same : (r.state (k+1)).cpu = {raw t with external := (r.state (k+1)).cpu.external} := by
    unfold Platform.step at step
    unfold processor at cpu
    dsimp only at step
    rw [cpu] at step
    have result {d : PlatformState} {obs : StepObs} {rd : List PortReadEvent}
        {wr : List PortWriteEvent} {log : List Uart.Write}
        (h : Platform.retire r.env (before r k) (raw t) rd wr log = .next d obs) :
        d.cpu = {raw t with external := d.cpu.external} := by
      unfold Platform.retire at h
      cases h
      rfl
    exact result step
  have frame : ∀ x : Word, (∀ v, (x,v) ∉ storesAt r.env (before r k)) →
      t.external.ram[x]? = (r.state k).cpu.external[x]? := by
    intro x empty
    rw [log] at empty
    rw [← stage_ram]
    exact (eff.2.2.1 x (fun b mem => empty b (List.mem_reverse.mpr mem))).2
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [same]
    exact eff.1
  · intro del
    have blocked : (stage r k).Event_Blocked.NMI_BLOCKED = false := by
      unfold stage
      rw [before_eq]
      rcases r.signals k with _ | (_ | v) <;> exact del.1
    have after : (r.state (k+1)).cpu.Event_Blocked.NMI_BLOCKED = true := del.2
    rw [same] at after ⊢
    exact eff.2.1 blocked after
  · intro m found
    unfold Device.memory at found
    rw [cpu] at found
    cases found
    exact frame
  · intro x prot empty
    rw [Device.outside o.booted (cov.mono (Nat.le_succ k)) cpu prot.excluded]
    exact frame x empty
  · intro x prot live
    rw [Device.outside o.booted (cov.mono (Nat.le_succ k)) cpu prot.excluded]
    rw [← stage_ram] at live
    exact eff.2.2.2.1 x live

end JobChannel.HTTPS.Agent.Low
