import Kernel.Proofs.RunServiceLink
import Kernel.Proofs.DmaRunSpan
import Kernel.Proofs.RunServiceOrdinary
import Kernel.Proofs.RunServiceUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j : Nat} {o : StepObs}

structure Initialized (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) : Prop where
  active : Active e sig b 0 [] k x
  tx : EgressRun.BeforeTx e sig b k x
  hardware : DmaRun.Hardware x.nic.dev
  read : x.nic.dev.ctrl.readRequest = none
  admin : x.nic.dev.ctrl.adminTail = none
  budget : DmaRun.EventBudget x.nic.dev

theorem Initialized.edge (a : Initialized e sig b k x) (hb : Booted pin w e b)
    (step : Edge e sig k x y o) (pre : Preserves e sig k x y o) (quiet : o.mmioWrites = []) :
    Initialized e sig b (k+1) y := by
  have silent : EgressRun.QuietTx k x y o := by
    unfold EgressRun.QuietTx Tx.txDoorbellWrites
    rw [quiet]
    rfl
  have tx := (a.tx.edge hb step silent).2
  have idle : DmaRun.BootIdle x.nic.dev := ⟨a.read,a.admin,a.tx.idle.1,a.tx.idle.2.1⟩
  have rx := (a.active.edge step pre).1
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp step
  let u := raiseSignal (sig k) x
  have same : u.nic = x.nic := (raised_fields _ _).1
  have dma : u.nic.cfg.dma = c6iMetalLayout.nicDma := by rw [same,a.active.scheduled.dma]
  have onl : DmaRun.Hardware u.nic.dev := by rw [same]; exact a.hardware
  have none : DmaRun.BootIdle u.nic.dev := by rw [same]; exact idle
  have paid : DmaRun.EventBudget u.nic.dev := by rw [same]; exact a.budget
  have regs : NicBar.AenqRegs u.nic.cfg t.external.ram := by
    rw [same]
    exact a.active.aenq.keep (pre.register.cpu bus.ram)
  obtain ⟨hw,free,event⟩ := DmaRun.hardware_step (a := RunSecurity.replaceRam u t.external.ram)
    (t := t) e dma onl none quiet (.refl _) paid regs
  exact ⟨rx,tx,hw,free.read,free.admin,event.budget paid⟩

def NoDoorbell (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => Preserves e sig k x y o ∧ o.mmioWrites = []

theorem Initialized.through (a : Initialized e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig (NoDoorbell e sig) k x j y) : Initialized e sig b j y :=
  path.fold (Initialized e sig b) a fun _ _ _ _ before step chk => before.edge hb step chk.1 chk.2

theorem Initialized.quiet (a : Initialized e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig (NicExec.Quiet w e sig) k x j y) : Initialized e sig b j y :=
  path.fold (Initialized e sig b) a fun _ _ _ _ before step chk =>
    before.edge hb step (.quiet chk before.active.scheduled.dma) chk.tracked.quiet.2.2

theorem Initialized.slot (a : Initialized e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig (SlotModel.KernelChecked w e sig) k x j y) : Initialized e sig b j y :=
  a.through hb (path.map fun _ _ _ _ _ hit =>
    ⟨(OrdinaryCheck.ofKernel hit).preserves,hit.live.quiet.2.2⟩)

theorem Initialized.first (a : Initialized e sig b k x)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) k) (words : Counters x.cpu.external 0) :
    Resident e sig b 0 k x ∧ DmaRun.Idle (traceWith e sig b) (obsWith e sig b) k ∧
      EgressRun.UserDebt w (traceWith e sig b) (obsWith e sig b) k x := by
  have actual := a.tx.state
  subst x
  exact ⟨a.active.resident words,DmaRun.Idle.first first a.tx a.read a.admin a.hardware a.budget⟩

end Kernel.Proofs.Direct.RunService
