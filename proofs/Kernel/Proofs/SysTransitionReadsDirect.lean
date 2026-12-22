import Kernel.Proofs.SysTransitionSecureGuard

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a b c : PlatformState} {o : StepObs} {D : Addr → Prop}
  {J : Addr → UInt8 → Prop} {t u : BusCpu} {x : View} {pc : Addr} {op : Form}

theorem bus_unique (h : BusStep e a t) (g : BusStep e a u) : t = u := by
  unfold BusStep at h g
  rw [h] at g
  injection g with g
  injection g

theorem uniform_private (h : InterruptReplay.Uniform e a t) : PrivateReplay e a t := by
  intro m same
  obtain ⟨u,run,rel⟩ := h.replay KeyHandoff.page_separate (RunSecurity.replacement same)
  exact ⟨u,run,rel.agree⟩

theorem uniform_reads (h : InterruptReplay.Uniform e (raiseSignal (sig k) a) t) :
    ReadsAt e sig k a := by
  intro _ _ _ u step
  rw [bus_unique step h.1]
  exact uniform_private h

variable [Kernel.Proofs.NetworkConfig]

theorem pause_reads (p : HighCert.KernelPauseStep w e sig k a c o) : ReadsAt e sig k a := by
  cases p.slot with
  | enter q => exact uniform_reads (RunNmi.uniform_enter q.prepared)
  | leave q => exact uniform_reads q.returning.uniform

theorem readsDirect (wit : HighCert.Witness D J w e sig k b c o x pc op)
    (site : SlotModel.Site pc op) : ReadsAt e sig k b := by
  have mt := wit.same.direct
  obtain ⟨g,_⟩ := site.stable mt wit.guard
  have rip : b.cpu.RIP = pc := mt.pc.trans wit.ip
  have here : SlotModel.Site b.cpu.RIP op := by rw [rip]; exact site
  obtain ⟨_,_,_,_,_,_,_,_,issue,_⟩ :=
    SlotModel.ordinary (sig := sig) (i := k) wit.ready.toReady wit.clear here g
  exact uniform_reads issue.uniform

end Kernel.Proofs.Direct.SlotModel.SysTransition
