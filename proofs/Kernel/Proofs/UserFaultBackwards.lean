import Kernel.Proofs.UserFaultCleanupEvent
import Kernel.Proofs.UserFaultGuardControl

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {b d c : PlatformState} {o r : StepObs}

def ReturnPC (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (b : PlatformState) : Prop :=
  RunControl b ∧ (b.cpu.RIP = KernelLinkMap.pinned.nmiIretqPc →
    b.cpu.Event_Blocked.NMI_BLOCKED = true →
    ∀ {c o}, Edge e sig k b c o → inText c.cpu.RIP)

namespace ReturnPC

theorem ready (h : Ready w e b) (pc : inText b.cpu.RIP) : ReturnPC e sig k b :=
  ⟨⟨fun _ => pc,h.masked⟩,fun _ blocked => by rw [h.free] at blocked; contradiction⟩

theorem enter (p : Resume.RoundTrip w e sig k b d c o r) (h : Ready w e b)
    (after : ReturnPC e sig (k+1) d) : ReturnPC e sig k b := by
  have text := after.2 p.delivery.rip p.block.2 p.leave
  rw [p.restore.resumes.2.1] at text
  exact ready h text

omit [Kernel.Proofs.NetworkConfig] in
theorem leave (edge : Edge e sig k d c o) (control : RunControl d) (priv : c.cpu.CPL = 0)
    (after : ReturnPC e sig (k+1) c) : ReturnPC e sig k d := by
  refine ⟨control,?_⟩
  intro _ _ y obs step
  have eq := PlatformStepResult.next.inj (step.symm.trans edge)
  rw [eq.1]
  exact after.1.text priv

theorem kernel (ev : KernelChecked w e sig k b c o)
    (after : ReturnPC e sig (k+1) c) : ReturnPC e sig k b := by
  rcases ev with p | ⟨_,ret⟩
  · cases p with
    | enter q => exact enter q.trip q.before after
    | leave q =>
      refine leave q.trip.leave ⟨?_,?_⟩ q.ready.core.priv after
      · intro _
        rw [q.trip.delivery.rip]
        exact ⟨by decide,by decide⟩
      · have eq := SlotModel.stepCpu q.trip.enter (RunNmi.uniform_enter q.prepared).1
        exact (congrArg interruptFlag eq).trans (RunNmi.enter_masked e _)
  exact ready ret.before ret.site.bytes.1

theorem trap (ev : Trap.Checked w e sig k b c o)
    (after : ReturnPC e sig (k+1) c) : ReturnPC e sig k b := by
  rcases ev with p | ⟨_,ret⟩
  · cases p with
    | enter q => exact enter q.trip q.before after
    | leave q => exact leave q.trip.leave (Journal.mid q) q.ready.core.priv after
  exact ready ret.before ret.site.bytes.1

theorem reload (ev : Direct.UserMap.ReloadWrite w e sig k b c o)
    (after : ReturnPC e sig (k+1) c) : ReturnPC e sig k b := by
  have fi : interruptFlag c.cpu = interruptFlag (raiseSignal (sig k) b).cpu :=
    extractLsb'_rflags_of_fixedPart ev.fixed 9 (by decide) (by decide) (by decide)
  have raised : interruptFlag (raiseSignal (sig k) b).cpu = interruptFlag b.cpu := by
    rcases sig k with _ | (_ | _) <;> rfl
  refine ⟨⟨fun _ => ev.pc.symm ▸ Direct.Schedule.encoded_cr3.1,
    (fi.trans raised).symm.trans after.1.masked⟩,?_⟩
  intro bad
  rw [ev.pc] at bad
  exact absurd bad (by decide)

theorem step (h : CleanupStep w e sig k b c o)
    (after : ReturnPC e sig (k+1) c) : ReturnPC e sig k b := by
  rcases h with ev | (ch | sw)
  · cases ev with
    | kernel s => exact kernel s after
    | trap s => exact trap s after
    | write s => exact reload s after
  · exact trap ch after
  · exact ready sw.control.ready (sw.pc.symm ▸ Direct.Schedule.encoded_cr3.1)

end ReturnPC

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
