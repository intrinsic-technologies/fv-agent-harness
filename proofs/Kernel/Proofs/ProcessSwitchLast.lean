import Kernel.Proofs.ProcessSwitchInterrupt
import Kernel.Proofs.AssemblyMatchedRest
import Kernel.Proofs.HighCopyIngressNetRxWords

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 560000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {o : StepObs}

private theorem kernelEnd (user : y.cpu.CPL = 3) (priv : y.cpu.CPL = 0) : FetchClear y :=
  absurd (priv.symm.trans user) (by decide)

variable [Kernel.Proofs.NetworkConfig]

private theorem pairedStepEnd (h : RunIngress.PairedStep w e sig b k x y o) :
    y.cpu.CPL = 0 := by
  rcases h with kc | tr | us | db | ⟨_,_,trace,_⟩
  · exact kc.priv.2
  · exact tr.priv.2
  · exact us.priv.2
  · exact db.priv.2
  exact trace.priv.2

private theorem pairedMoreEnd (edge : Edge e sig k x y o)
    (user : y.cpu.CPL = 3) (h : RunIngress.PairedMore w e sig k x y o) : FetchClear y := by
  rcases h with ⟨_,s⟩ | s | ⟨_,s⟩ | (kc | pause | ⟨_,_,_,_,_,_,site⟩) | ⟨_,_,_,site⟩ |
      ⟨i,f,step⟩ | s | ⟨_,s⟩
  · exact kernelEnd user s.priv.2
  · exact kernelEnd user s.priv.2
  · exact kernelEnd user s.check.priv.2
  · exact kernelEnd user kc.priv.2
  · exact kernelEnd user pause.priv.2
  · exact iretClear edge site
  · exact iretClear edge site
  · cases step with
    | pause p => exact kernelEnd user p.priv.2
    | sysret _ site => exact sysretClear (i := i) (f := f) edge (.inl site)
  · exact kernelEnd user s.priv.2
  exact kernelEnd user s.priv.2

theorem pairedClear (edge : Edge e sig k x y o) (user : y.cpu.CPL = 3)
    (h : RunIngress.PairedWithFilter w e sig b k x y o) : FetchClear y := by
  rcases h with all | ⟨_,_,_,_,_,_,_,tick⟩
  · rcases all with (basic | more) | ⟨s,ready,clear,pc,arg,root⟩ | ⟨_,_,secure,_⟩ |
        ⟨i,f,step⟩ | ⟨_,r,_,_,rfl,trip⟩ | ⟨next,off,src,ret⟩
    · exact kernelEnd user (pairedStepEnd basic)
    · exact pairedMoreEnd edge user more
    · obtain ⟨_,_,act,sw,_⟩ := Schedule.switch_action (i := some s) ready clear pc arg
        (UserMap.reload_installed ready root)
      obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (act.symm.trans edge)
      exact kernelEnd user sw.ready.core.priv
    · exact kernelEnd user secure.priv.2
    · rcases step with trap | last
      · exact kernelEnd user trap.priv.2
      cases last with
      | pause p => exact kernelEnd user (SlotModel.Trap.Checked.priv (.inl p)).2
      | sysret _ site => exact sysretClear (i := i) (f := f) edge (.inr site)
    · letI : Bindings := bindAt e (raiseSignal (sig (r+1)) x)
      have run := trip.returning.armed.ready
      unfold FetchClear
      rw [trip.leave.cpu]
      exact ⟨run.movss,run.singleStep,run.repeatClear⟩
    have bar : NicBar.KernelChecked w e sig k x y o := .inr ⟨next,off,src,ret⟩
    exact kernelEnd user bar.priv.2
  exact kernelEnd user tick.checked.kernel.priv.2

end Kernel.Proofs.Direct.ProcessSwitch
