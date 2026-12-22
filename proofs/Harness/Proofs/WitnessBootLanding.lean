import Harness.Proofs.WitnessBootCld
import Harness.Proofs.WitnessSessionPrefix
import Harness.Proofs.IrqMaskedPrefix

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Witness
open X86Proofs X86 X86.Machine X86.UserProcess X86.Helpers
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution Harness.Spec.Runtime Device Low
open Kernel.Spec.Guarantees IrqTransport
open scoped X86.Machine.Hardware

variable {r : KernelRun} {k : Nat}

def Landed (r : KernelRun) (k : Nat) : Prop :=
  letI := binding r k
  Entry.Landing (clearResumeFlag (IrqTransport.bus r.env (IrqTransport.pending (.No_Event,0) (before r k))))

structure Retired (r : KernelRun) (k : Nat) : Prop where
  covered : r.Covered (k+1)
  step : Platform.step r.env (before r k) = .next (r.state (k+1)) (r.obs k)
  entry : (r.state k).cpu.RIP = JobChannel.Startup.entry
  pc : (r.state (k+1)).cpu.RIP = BitVec.add JobChannel.Startup.entry 1#64
  df : dfBit (r.state (k+1)).cpu.RFLAGS = 0
  ring : (r.state (k+1)).cpu.CPL = 3
  ram : memory r.env (before r k) = some (r.state k).cpu.external

theorem Landed.retire (land : Landed r k) (first : FirstUser r.state k)
    (poll : Deferred r.env (before r k)) : Retired r k := by
  letI := binding r k
  let s := before r k
  let clear := IrqTransport.pending (.No_Event,0) s
  let v := (s.cpu.Current_Event,s.cpu.Interrupt_Vector)
  have start : Entry.Landing (clearResumeFlag (IrqTransport.bus r.env clear)) := land
  obtain ⟨t,run,pc,df,ring,ram⟩ := Entry.cld start
  have step := (step_clearResumeFlag (IrqTransport.bus r.env clear) start.ready).trans run
  have clean : processor r.env clear = (some (.next (raw t)),t.external.writesRev.reverse) := by
    unfold processor cpuStep Uart.runCpu
    change Uart.instruction clear.cpu (r.env.uartStatus clear.stepNum) = some (.next t) at step
    erw [step]
    rfl
  have result : (processor r.env (before r k)).1 = some (.next (pendingCpu v (raw t))) :=
    congrArg Prod.fst (processor_pending (s := clear) r.boot.2.1 v (deferred_none rfl) poll clean)
  have next := cpuNext result
  have cov : r.Covered (k+1) :=
    covered_succ_iff.mpr ⟨FirstUser.covered first,fun gap => gap.not_retires ⟨_,_,next⟩⟩
  have after := Irq.afterCpu result
  have entry : (before r k).cpu.RIP = _ := start.pc
  have user : t.CPL = (before r k).cpu.CPL := ring
  rw [before_eq] at entry user
  refine ⟨cov,next,?_,?_,?_,?_,?_⟩
  · rcases hs : r.signals k with _|(_|_) <;> rw [hs] at entry <;> exact entry
  · rw [after]; exact pc
  · rw [after]; exact df
  · rw [after]
    rcases hs : r.signals k with _|(_|_) <;> rw [hs] at user <;> exact user.trans first.1
  · unfold memory
    rw [result]
    exact congrArg some ((congrArg Uart.Bus.ram ram).trans (raised_ram r k))

private theorem pollAt (o : ScheduledKernel r) (first : FirstUser r.state k)
    (sig : r.signals = noSignals ∨ r.signals = signals) : Deferred r.env (before r k) := by
  have cov : r.Covered k := FirstUser.covered first
  have ready : NoUrgentEvent (r.state k).cpu := by
    rcases sig with quiet|live
    · have seed : (r.state 0).cpu.Current_Event ≠ .NMI_Event := by
        rcases Irq.maskedBootReady r with a|a <;> rw [a] <;> intro bad <;> contradiction
      have out := Irq.ready_at_prefix (start := 0) (n := k) o seed
        (fun _ _ => by rw [quiet]; intro bad; contradiction)
        (by rw [Nat.zero_add];exact cov)
      rwa [Nat.zero_add] at out
    · have irq := interrupted o live
      have seed : (r.state 1).cpu.Current_Event ≠ .NMI_Event := by
        rw [(irq.first.deliveryControls o).1]
        intro bad; contradiction
      have nz : k ≠ 0 := by
        intro z
        have user := first.1
        rw [z,(start_pc r).2] at user
        contradiction
      have eq : 1 + (k-1) = k := by omega
      have out := Irq.ready_at_prefix (start := 1) (n := k-1) o seed
        (fun j _ => by rw [live]; exact tail _ (by omega)) (by rw [eq]; exact cov)
      rwa [eq] at out
  have incoming : r.signals k ≠ some .nmi := by
    rcases sig with quiet|live
    · rw [quiet]; intro bad; contradiction
    rw [live]
    apply tail
    by_cases z : k = 0
    · have user := first.1
      rw [z,(start_pc r).2] at user
      contradiction
    omega
  exact deferred_masked (IrqMasked.raised ready incoming) (IrqMasked.raised_mask (o.masked cov))

theorem landing_step (kernel : Kernel) (first : FirstUser r.state k)
    (sig : r.signals = noSignals ∨ r.signals = signals) (land : Landed r k) :
    Retired r k := land.retire first (pollAt ⟨kernel⟩ first sig)

end JobChannel.HTTPS.Agent.Witness
