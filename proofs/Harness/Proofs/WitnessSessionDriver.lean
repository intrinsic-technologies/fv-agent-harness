import Harness.Proofs.FamilyChoice
import Kernel.Proofs.ConsoleReadyExport
import Harness.Proofs.IrqCoreJournal
import Harness.Proofs.PublicDriverSeries

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

noncomputable section

namespace JobChannel.HTTPS.Agent.Witness
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Statement Harness.Spec.Runtime
open Low Device Disclosure
open scoped X86.Machine.Hardware

variable {r : KernelRun} {i k n : Nat} {m : Monitor Nat} {q : Report}

def writes (r : KernelRun) (i : Nat) (cfg : Ena.Config) : Stores :=
  (storesAt r.env (before r i)).filter fun p => decide (cfg.writable p.1)

private theorem projection {cfg : Ena.Config} {a b : Ram} (h : Nic.Agree cfg a b) (xs : Stores) :
    Nic.Agree cfg (applyStores a (xs.filter fun p => decide (cfg.writable p.1)))
      (applyStores b xs) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons p ps ih =>
    by_cases hit : cfg.writable p.1
    · simp only [List.filter_cons,decide_eq_true hit,↓reduceIte]
      apply ih (a := a.insert p.1 p.2) (b := b.insert p.1 p.2)
      intro x hx
      simp only [Std.ExtHashMap.getElem?_insert,h x hx]
    · simp only [List.filter_cons,decide_eq_false hit,Bool.false_eq_true,↓reduceIte]
      apply ih (a := a) (b := b.insert p.1 p.2)
      intro x hx
      have ne : p.1 ≠ x := fun e => hit (e.symm ▸ hx)
      rw [Std.ExtHashMap.getElem?_insert,ite_eq_right (mt beq_iff_eq.mp ne),h x hx]

theorem issues (kernel : Kernel) (cov : r.Covered (i+1)) {b : Bus}
    (sync : Attached (r.state i) b) : Issues r i b (writes r i b.cfg) := by
  letI := binding r i
  obtain ⟨t,step⟩ := (next_iff_raw r.env (before r i)).mp ⟨_,_,scheduled kernel r i cov⟩
  have effect : IrqLatch.Effect (stage r i) t :=
    IrqLatch.step (L := large.layout) (sb := r.env.staticBindings) (before r i).tsc
      ⟨r.boot.2.1.1,r.boot.2.1.2.2.1⟩ step
  obtain ⟨xs,trace,ram⟩ := effect.2.2.2.2
  have cpu : (processor r.env (before r i)).1 = some (.next (raw t)) := by
    unfold processor cpuStep Uart.runCpu
    rw [step]
    rfl
  have actual : storesAt r.env (before r i) = t.external.storesRev.reverse := by
    unfold storesAt Uart.stores
    rw [step]
  have logged : t.external.storesRev = xs := trace.trans (List.append_nil _)
  intro mem found
  unfold Device.memory at found
  rw [cpu] at found
  cases found
  change Nic.Agree b.cfg (applyStores b.ram (writes r i b.cfg)) t.external.ram
  rw [ram,stage_ram,writes,actual,logged,←sync.ram]
  exact projection (Nic.mask_agree _ _) _

def driver (r : KernelRun) (q : Report) : Device.Driver Nat where
  mac := r.world.deviceMac
  initial := Boot.reset r.world
  report := q
  start := 0
  act := fun i b _ =>
    ⟨i+1,Device.environment r.env b.index,writes r i b.cfg,prints r.env (before r i)⟩

theorem script (kernel : Kernel) (skip : Nat → Prop) (ps : List Pulse)
    (atTick : m.state = i) (sync : Synced m r i)
    (cov : r.Covered (i + ps.length)) : Script (driver r q) r skip i m ps := by
  induction ps generalizing i m with
  | nil => exact .nil
  | cons p ps ih =>
    have step : r.Covered (i+1) := cov.mono (by simp)
    have driven : Driven ((driver r q).act m.state m.bus p) m.bus r i := by
      rw [atTick]
      exact ⟨rfl,issues kernel step sync.device,rfl⟩
    refine .device driven (ih ?_ ?_ (cov.mono (by simp [Nat.add_comm,Nat.add_left_comm])))
    · change m.state+1 = i+1
      rw [atTick]
    obtain ⟨selected,fit⟩ := reporting kernel r (i+1) step
    have tick := driven.tick (d := driver r selected) (stepOK kernel r i step) rfl fit sync
    exact tick.1

theorem driver_inputs (kernel : Kernel) (log : Pipes.Tape) (ps : List Pulse)
    (sel : q.Selected r ps.length) (cov : r.Covered ps.length) :
    Device.Inputs (driver r q) r k n log ps :=
  ⟨rfl,rfl,sel,script kernel _ ps rfl (startSync rfl) (by simpa only [Nat.zero_add] using cov),cov⟩

def SingleReport (r : KernelRun) (n : Nat) : Prop :=
  ∀ i < n, (r.state i).cpu.RIP = KernelLinkMap.pinned.bootReportEntryPc →
    (r.state i).cpu.CPL = 0 →
    ∀ j < n, (r.state j).cpu.RIP = KernelLinkMap.pinned.bootReportEntryPc →
      (r.state j).cpu.CPL = 0 → i = j

theorem report_of_first (kernel : Kernel) (first : FirstUser r.state k)
    (ready : ∀ j, r.env.uartStatus j = 0x60) (le : k ≤ n) (only : SingleReport r n) :
    ∃ q : Device.Report, q.Selected r n := by
  have cov : r.Covered k := FirstUser.covered first
  have written : serial r k ≠ [] :=
    @Kernel.Proofs.Guarantees.readyWrites_everyDestination deploymentDestination
      r.world r.env r.signals r.initial k r.boot ready first.1
  obtain ⟨j,lt,hv,online,count,pc,mode,number,bound,status,cpuid,_⟩ :=
    (kernel.egress.bootConsole.2 _ _ _ r.boot r.signals k cov).2.1 written
  refine ⟨⟨hv,online,⟨count,by omega⟩⟩,?_⟩
  intro i hi hpc hmode
  have same := only i hi hpc hmode j (Nat.lt_of_lt_of_le lt le) pc mode
  subst i
  refine ⟨?_,status,number.symm⟩
  intro regs read
  obtain ⟨out,hit,bit⟩ := cpuid (r.state j).cpu 0
  rw [read] at hit
  cases hit
  exact bit

end JobChannel.HTTPS.Agent.Witness
