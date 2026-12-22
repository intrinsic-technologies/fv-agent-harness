import Kernel.Proofs.NicBarPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b c : PlatformState} {o : StepObs} {next : Addr} {off : Nat} {src : Source}

namespace Retirement
variable (h : Retirement w e sig next off src i b c o)
include h

theorem edge : Edge e sig i b c o := by
  obtain ⟨t,issue,rfl,rfl⟩ := h.bus
  exact issue.step.retire

theorem safe : Ring0StepSafe e (raiseSignal (sig i) b) := by
  obtain ⟨t,issue,_⟩ := h.bus
  exact issue.safe (h.before.raise _)

theorem privateStep : PrivateStep w e (raiseSignal (sig i) b) c o := by
  obtain ⟨t,issue,rfl,rfl⟩ := h.bus
  exact issue.privateStep

theorem uart : o.uartWrites = [] := by
  obtain ⟨t,issue,_,rfl⟩ := h.bus
  exact issue.uart

theorem ports : o.portReads = [] ∧ o.portWrites = [] := by
  obtain ⟨t,issue,_,rfl⟩ := h.bus
  exact issue.raw.port.empty

theorem ready : Ready w e c := by
  obtain ⟨t,issue,rfl,_⟩ := h.bus
  exact issue.ready (h.before.raise _)

theorem noDelivery : ¬ Resume.Delivered b c := by
  intro del
  exact Bool.noConfusion (h.ready.cpu.free.symm.trans del.2)

theorem frame : Frame (fun p => ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) b.cpu.external c.cpu.external := by
  obtain ⟨t,issue,rfl,_⟩ := h.bus
  rw [← (raised_fields (sig i) b).2.2.2.2.1]
  exact issue.frame (h.before.raise _)

theorem fixed : Frame (Fixed w) b.cpu.external c.cpu.external :=
  h.frame.mono (fixed_disjoint h.before.cpu.world)

theorem ram : retiredMemory e (raiseSignal (sig i) b) =
    some (store b.cpu.external off (src.value (view b))) := by
  obtain ⟨t,issue,_⟩ := h.bus
  rw [issue.step.ram,issue.ram,view_raise,(raised_fields (sig i) b).2.2.2.2.1]

theorem stores : storesAt e (raiseSignal (sig i) b) =
    BusMemory.entries (ptr off) (src.value (view b)) := by
  obtain ⟨t,issue,_⟩ := h.bus
  rw [issue.stores,view_raise]

theorem events : o.mmioWrites =
    barEvents b.nic.cfg (store b.cpu.external off (src.value (view b))) := by
  obtain ⟨t,issue,_,rfl⟩ := h.bus
  change barEvents (raiseSignal (sig i) b).nic.cfg t.external.ram = _
  rw [issue.ram,view_raise,(raised_fields (sig i) b).2.2.2.2.1,(raised_fields (sig i) b).1]

theorem trigger (hit : off ∈ triggers) :
    o.mmioWrites = if (src.value (view b)).toNat.toUInt32 = sentinel then []
      else [⟨off,(src.value (view b)).toNat.toUInt32⟩] :=
  h.events.trans (events_store h.before.precise.ready.events hit _)

end Retirement

theorem Checked.uart (h : Checked w e sig i b c o) : o.uartWrites = [] := by
  rcases h with irq | ⟨_,_,_,write⟩
  · exact irq.tracked.uart
  · exact write.uart

theorem Checked.ring (h : Checked w e sig i b c o) : b.cpu.CPL = 0 := by
  rcases h with irq | ⟨_,_,_,write⟩
  · exact irq.quiet.ring
  · exact write.before.cpu.core.priv

end Kernel.Proofs.Direct.NicBar
