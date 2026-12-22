import Kernel.Proofs.FamilyVmRxCopySpan
import Kernel.Proofs.HighCopyIngressNetRxClear

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}

theorem rxServiceStep {k : Nat} {c : PlatformState} {o : StepObs}
    (tick : RunIngress.RxCopy.RingTick e sig b k a c o)
    (events : ∀ u ∈ o.mmioWrites, u.offset = Reg.rxSqDb)
    (idle : RxIdle a.nic.dev) (receiver : ∃ h, RunService.Active e sig b h [] k a) :
    RunIngress.ServiceAt e (raiseSignal (sig k) a) ∧
      ∃ h, RunService.Active e sig b h [] (k+1) c := by
  have edge := tick.1
  obtain ⟨h,active⟩ := receiver
  have layout : RunIngress.RxSqLayout a.nic.dev := by
    obtain ⟨_,run⟩ := active
    intro q base found sq
    obtain ⟨addr,depth⟩ := run.ring.sqBase q found
    exact ⟨Option.some.inj (sq.symm.trans addr),depth⟩
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp edge
  change ∀ u ∈ barEvents (raiseSignal (sig k) a).nic.cfg t.external.ram, u.offset = Reg.rxSqDb at events
  rw [(raised_fields (sig k) a).1] at events
  have give (writes : DmaRun.ServiceTargets a.nic.cfg a.nic.dev t.external.ram
      (e.nicInput a.stepNum)) : RunIngress.ServiceAt e (raiseSignal (sig k) a) :=
    .of_raised bus writes (idle.inputs _ events layout writes)
      (.empty (idle.beforeFetch (e.nicInput a.stepNum) events).1)
  rcases tick.2 with safe | repost
  · refine ⟨give (active.targets edge bus safe),h,?_⟩
    obtain ⟨live,run⟩ := active
    obtain ⟨tail,next⟩ := run.step bus (safe.bus bus) (safe.eventsAt edge bus)
      (run.capture edge bus safe)
    exact ⟨live ++ tail,next⟩
  · obtain ⟨other,_,r,_,live,step,_,store,word,posted,run⟩ := repost
    have eq := RunSecurity.bus_unique step bus
    subst other
    obtain ⟨tail,after⟩ := run.repost bus store word posted
    exact ⟨give (run.repostTargets bus store word posted),r+1,live ++ tail,after⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
