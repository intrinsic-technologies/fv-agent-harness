import Kernel.Proofs.NicExecGuard
import Kernel.Proofs.NicExecDevice
import Kernel.Proofs.RunMacStart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c : PlatformState} {i j : Nat} {o : StepObs} {t : BusCpu}

theorem Quiet.cr3 (q : Quiet w e sig i b c o) : c.cpu.CR3 = b.cpu.CR3 := by
  have eq := (raised_fields (sig i) b).2.2.2.2.2.2.2.1
  cases q with
  | issue _ step =>
    obtain ⟨_,issue,svc⟩ := step.service
    rw [svc.cpu]
    exact Eq.trans (congrArg (·.CR3) issue.raw.fixed) eq
  | enter _ trip =>
    rw [trip.enter.cpu]
    exact eq
  | leave trip =>
    rw [trip.leave.cpu]
    exact eq

theorem Quiet.nextRing (q : Quiet w e sig i b c o) : c.cpu.CPL = 0 := by
  cases q with
  | issue _ step =>
    obtain ⟨_,issue,svc⟩ := step.service
    rw [svc.cpu]
    exact Eq.trans (congrArg (·.CPL) issue.raw.fixed) (step.ready.raise (sig i)).cpu.core.priv
  | enter _ trip =>
    rw [trip.enter.cpu]
    exact trip.raised.core.priv
  | leave trip => exact trip.boundary.core.priv

theorem cr3Through (path : Span e sig (Quiet w e sig) i b j c) : c.cpu.CR3 = b.cpu.CR3 :=
  path.fold (fun _ a => a.cpu.CR3 = b.cpu.CR3) rfl
    (fun _ _ _ _ prev _ q => q.cr3.trans prev)

theorem Guarded.noFlag (h : Guarded w e sig i b c o) (j : Fin 4) (v : UInt8) :
    (MacLog.flagAddr j,v) ∉ storesAt e (raiseSignal (sig i) b) := by
  intro mem
  apply (h.2 _ _ mem).2
  change Window 0x62a9d8 4 (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 j.val)
  unfold Window
  rw [← BitVec.ofNat_add,addr_nat (by omega)]
  omega

theorem Guarded.flagAfter (h : Guarded w e sig i b c o) (hw : valid w)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : b.nic.cfg.mmioBase = w.nicMmioBase)
    (edge : Edge e sig i b c o) :
    ramReadU32 c.cpu.external MacLog.flag = ramReadU32 b.cpu.external MacLog.flag := by
  apply MacLog.flag_frame
  intro j
  apply (RunMac.quiet h.1).replay.unchangedRead edge dma bar _ (MacLog.select.empty.mpr (h.noFlag j))
  intro hit
  unfold NicMemory at hit
  rw [nic_addr hw] at hit
  change DeviceSafe _ at hit
  have bss := MacLog.flag_bss j
  unfold inBSS at bss
  unfold DeviceSafe at hit
  omega

end Kernel.Proofs.Direct.NicExec
