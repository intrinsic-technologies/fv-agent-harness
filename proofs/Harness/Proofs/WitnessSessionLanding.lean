import Harness.Proofs.WitnessBootLanding
import Harness.Proofs.IrqPhysicalReady
import Harness.Proofs.IrqCoreLocks
import Harness.Proofs.IrqReleaseSafety

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Witness

open X86Proofs X86 X86.Machine X86.Helpers Harness.Spec.Runtime Device Low
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Elf Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware

variable {r : KernelRun} {k : Nat}

theorem service_entry : elfEntry synthetic = 0x100000000 ∧ baByte synthetic 0x1000 = 0xFC := by
  have h := Synthetic.startup.2.2.2.2.2.2 ⟨0,by decide⟩
  exact ⟨Synthetic.startup.2.1,h⟩

noncomputable def atFetch (r : KernelRun) (k : Nat) :=
  beforeFetch (clearResumeFlag (IrqTransport.bus r.env (Irq.clearPending (before r k))))

def ReadsEntry (r : KernelRun) (k : Nat) : Prop :=
  letI := binding r k
  let byte := (baByte r.world.elfService 0x1000).toBitVec
  let s := atFetch r k
  ∀ i < 2, (Mem_Fetch s.RIP 8).run (afterFetches s i) = (.ok byte,afterFetches s (i+1))

theorem landed_of_reads (kernel : Kernel) (first : FirstUser r.state k)
    (image : r.world.elfService = synthetic)
    (entry : (r.state k).cpu.RIP = BitVec.ofNat 64 (elfEntry r.world.elfService))
    (mode : Irq.FetchMode (r.state k)) (reads : ReadsEntry r k) : Landed r k := by
  letI := binding r k
  have o : ScheduledKernel r := ⟨kernel⟩
  have cov : r.Covered k := FirstUser.covered first
  have flag := (o.cleanLocks cov).2.2.2.2.2
  have ready : Irq.FetchMode (before r k) := by
    rw [before_eq]
    rcases r.signals k with _|(_|_) <;> exact mode
  have scan := reads 0 (by decide)
  have opcode := reads 1 (by decide)
  rw [image,service_entry.1] at entry
  rw [image,service_entry.2,afterFetches_zero] at scan
  rw [image,service_entry.2] at opcode
  refine ⟨rf_ready_external ready.1 _,?_,ready.2,?_,scan,opcode⟩
  · change (before r k).cpu.RIP = JobChannel.Startup.entry
    rw [before_eq]
    rcases r.signals k with _|(_|_) <;> exact entry
  · change (before r k).cpu.«MSRLIST::In_Process» = false
    rw [before_eq]
    rcases r.signals k with _|(_|_) <;> exact flag

theorem service_retirement (kernel : Kernel) (sig : SignalSchedule)
    (schedule : sig = noSignals ∨ sig = signals) :
    let r := boot kernel sig
    ∀ k, FirstUser r.state k →
      (r.state k).cpu.RIP = BitVec.ofNat 64 (elfEntry r.world.elfService) →
      Irq.FetchMode (r.state k) → ReadsEntry r k → Retired r k := by
  intro r k first pc mode reads
  exact landing_step kernel first schedule
    (landed_of_reads kernel first rfl pc mode reads)

theorem first_user_prefix (kernel : Kernel) (first : FirstUser r.state k)
    (cov : r.Covered (k+1)) :
    NoIssue r k ∧ Pipes.Changes r k 0 .idle ∧
    ServiceSteps r k 1 Witness.bootTask (atEntry r k).trace noTransfer ∧
    (∀ server, Authenticated (atEntry r k).trace.receipts server) ∧
    (Open (r.state k).cpu.external → Pipes.Checked r k noTransfer 1) ∧
    ∃ q, ∀ n ≤ k+1, Prefix (driver r q) engine () (atEntry r k) n := by
  have tick : Release.UserTick r k 0 := ⟨first.1,(BootInduct.launch kernel first).active,cov⟩
  have stable := tick.stays ⟨kernel⟩
  have idle := stays_idle stable
  have quiet := tick.quiet ⟨kernel⟩
  refine ⟨quiet,idle,service_steps (noTransfer_pre 1),authenticated _ _ _ _,?_,?_⟩
  · intro opened
    have frames : Pipes.Frames r k 0 := ⟨opened,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
    refine ⟨(tick.waits ⟨kernel⟩ frames).frames,?_,?_⟩
    · intro i lt
      obtain rfl : i = 0 := by omega
      exact idle
    · intro i lt _
      obtain rfl : i = 0 := by omega
      exact quiet
  · obtain ⟨q,fit,play⟩ := replay kernel cov
    exact ⟨q,prefixes_of_client kernel (client_of_idle idle) cov fit (play _ (wire_length r k)).1⟩

theorem reported_prefix (kernel : Kernel) (first : FirstUser r.state k)
    (cov : r.Covered (k+1)) {q : Report} (profile : q.Selected r k) :
    Device.Inputs (driver r q) r k 1 noTransfer (onWire r k) ∧
    ∀ n ≤ k+1, Prefix (driver r q) engine () (atEntry r k) n := by
  have idle := (first_user_prefix kernel first cov).2.1
  have selected := selected_next profile first.1
  have fit := selected.fits kernel cov
  have table : Script (driver r q) r (fun _ => False) 0 (driver r q).init (onWire r k) :=
    script kernel _ _ rfl (startSync rfl) (by rw [Nat.zero_add,wire_length]; exact cov)
  have steps := table.tracks kernel (fun _ bad => bad.elim) rfl
    (by rw [Nat.zero_add,wire_length]; exact fit) (startSync rfl)
    (by rw [Nat.zero_add,wire_length]; exact cov)
  exact ⟨inputs kernel (atEntry r k) _ q selected cov,
    prefixes_of_client kernel (client_of_idle idle) cov fit steps⟩

end JobChannel.HTTPS.Agent.Witness
