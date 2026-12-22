import Kernel.Proofs.RunServiceScheduled
import Kernel.Proofs.RunServiceProgrammed
import Kernel.Proofs.RunServiceRelease
import Kernel.Proofs.DmaRunUserReady

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192

structure Running (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k h : Nat) (live : List RxCompletion) (x : PlatformState) : Prop
    extends Scheduled e sig b k x where
  enabled : Enabled x.nic.dev
  ring : Ring (Origin e sig b k) h live x.nic.dev x.cpu.external
  programmed : Programmed x.nic.cfg x.nic.dev x.cpu.external

def Active (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (h : Nat) (live : List RxCompletion) (k : Nat) (x : PlatformState) : Prop :=
  ∃ tail, Running e sig b k h (live ++ tail) x

abbrev Reading (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (h : Nat) (c : RxCompletion) (live : List RxCompletion) :=
  Active e sig b h (c :: live)

variable {e : PlatformEnv} {sig : SignalSchedule} {b x : PlatformState}
  {k h : Nat} {live : List RxCompletion} {c : RxCompletion}

theorem Scheduled.count (a : Scheduled e sig b k x) :
    frontier x.nic.dev = produced e sig b k := by
  rw [produced,a.actual]

theorem Running.active (run : Running e sig b k h live x) :
    Active e sig b h live k x := ⟨[],by simpa using run⟩

theorem Running.reading (run : Running e sig b k h (c :: live) x) :
    Reading e sig b h c live k x := run.active

theorem Active.scheduled (inv : Active e sig b h live k x) : Scheduled e sig b k x := by
  obtain ⟨_,run⟩ := inv
  exact run.toScheduled

theorem Active.programmed (inv : Active e sig b h live k x) :
    Programmed x.nic.cfg x.nic.dev x.cpu.external := by
  obtain ⟨_,run⟩ := inv
  exact run.programmed

theorem Active.rxReady (inv : Active e sig b h live k x) : DmaRun.RxReady x.nic.dev := by
  obtain ⟨_,run⟩ := inv
  exact run.ring.rxReady

theorem Active.admin (inv : Active e sig b h live k x) :
    NicBar.AdminRegs x.nic.cfg x.cpu.external := inv.programmed.admin

theorem Active.aenq (inv : Active e sig b h live k x) :
    NicBar.AenqRegs x.nic.cfg x.cpu.external := inv.programmed.aenq

theorem Active.tx (inv : Active e sig b h live k x) :
    EgressRun.TxProgrammed x.nic.dev := inv.programmed.tx

theorem Active.ready (inv : Active e sig b h live k x) :
    DmaRun.UserReady x.nic.cfg x.nic.dev x.cpu.external :=
  ⟨inv.rxReady,inv.tx.geometry,fun _ => inv.admin,fun _ => inv.aenq,
    fun _ => inv.tx.latch,fun _ => inv.tx.stopped⟩

end Kernel.Proofs.Direct.RunService
