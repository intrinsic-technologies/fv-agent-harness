import Kernel.Proofs.SysTransitionReadsDirect
import Kernel.Proofs.HighCertTrapPlan
import Kernel.Proofs.UserFaultGuardControl
import Kernel.Proofs.SysTransitionRetryControl

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (WithControl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n i : Nat} {a b c : PlatformState} {o : StepObs} {D : Addr → Prop}
  {J : Addr → UInt8 → Prop} {I R : Resume.Post} {Q : View → Prop} {x : View} {pc : Addr}
  {op : Form}

theorem trap_stage (h : HighCert.TrapSecure D J w e sig k b c o) :
    Frame bootScratch.contains b.cpu.external c.cpu.external := by
  cases h with
  | issue wit _ =>
    obtain ⟨t,issued,served⟩ := wit.bus
    have pre := wit.ready.toReady.raise (sig k)
    rw [← (raised_fields (sig k) b).2.2.2.2.1]
    exact (issued.frame.mono fun p hp => stage_target p hp).trans
      (device_frame_on served.exactStep issued.uniform.1.ram pre.dma pre.bar
        fun p hp => (UserRun.stable_away pre.world (KeyHandoff.stage_stable 0 p hp)).2)
  | pause p => exact (KeyHandoff.trap_checked (.inl p)).2

theorem trap_guard_at (h : HighCert.TrapSecure D J w e sig k b c o)
    (reads : ReadsAt e sig k b) : KeyHandoff.GuardCheck e sig k b c o := by
  cases h with
  | issue wit live =>
    obtain ⟨t,issued,served⟩ := wit.bus
    have pre := wit.ready.toReady.raise (sig k)
    refine ⟨KeyHandoff.Guarded.ofStep served.exactStep ?_,trap_stage (.issue wit live)⟩
    intro v act ne m _ same
    obtain ⟨_,alt,rel⟩ := reads v act ne t issued.uniform.1 m same
    exact KeyHandoff.paired pre.world pre.dma pre.bar issued.uniform.1 same alt rel
  | pause p => exact KeyHandoff.trap_checked (.inl p)

theorem trap_pause_reads (p : Trap.Interruption w e sig k a c o) : ReadsAt e sig k a := by
  cases p with
  | enter q => exact uniform_reads (RunNmi.uniform_enter q.prepared)
  | leave q => exact uniform_reads q.returning.uniform

theorem trap_readsDirect (wit : HighCert.TrapWitness D J w e sig k b c o x pc op)
    (site : SlotModel.Site pc op) : ReadsAt e sig k b := by
  have mt := wit.same.direct
  obtain ⟨g,_⟩ := site.stable mt wit.guard
  have rip : b.cpu.RIP = pc := mt.pc.trans wit.ip
  have here : SlotModel.Site b.cpu.RIP op := by rw [rip]; exact site
  obtain ⟨_,_,_,_,_,_,_,_,issue,_⟩ :=
    SlotModel.ordinary (sig := sig) (i := k) wit.ready.toReady wit.clear here g
  exact uniform_reads issue.uniform

omit [Kernel.Proofs.NetworkConfig] in
theorem reads_service (root : ∀ v : Fin 16,
    c6iMetalLayout.activeSlotOfCR3 (raiseSignal (sig k) a).cpu.CR3 = some v → v = 0) :
    ReadsAt e sig k a :=
  fun v act ne => (ne (root v act)).elim

end Kernel.Proofs.Direct.SlotModel.SysTransition
