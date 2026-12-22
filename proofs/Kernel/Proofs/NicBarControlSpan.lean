import Kernel.Proofs.NicBarControlRun
import Kernel.Proofs.RunServiceFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {b x y : PlatformState}
  {e : PlatformEnv} {sig : SignalSchedule} {h i j : Nat} {up : Bool}

theorem Result.rxControl (result : Result w e sig 0x2091bc Reg.rxSqDb (.reg 0) i x j y)
    (state : EventState h up x) (prep : RunService.Preparing e sig b i x)
    (word : ((view x).reg 0).setWidth 32 = 32) (entries : RxEntries x.cpu.external 32) :
    ControlRun h up e sig i x j y ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits := by
  obtain ⟨l,a,obs,rfl,path,mt,_,_,ret⟩ := result.last
  have quiet := path.map (Q := NicExec.Quiet w e sig) fun _ _ _ _ _ irq => irq.quiet
  obtain ⟨before,credits⟩ := state.throughQuiet quiet
  obtain ⟨prepare,ring⟩ := prep.through quiet
  have val : Source.value (.reg 0) (view a) = 32 := by
    change ((view a).reg 0).setWidth 32 = 32
    rw [View.reg,mt.regs]
    exact word
  have event : obs.mmioWrites = [⟨Reg.rxSqDb,32⟩] := by
    rw [ret.trigger (by decide),val]
    rfl
  obtain ⟨step,paid⟩ := before.state.rx ret.edge ret.ram event
    (control_store _ _ (by unfold OtherWord; decide)) prepare.empty prepare.enabled.1
    prepare.enabled.2 (entries.frame (ring.trans (rx_bar _ _)))
  exact ⟨before.next ret.edge step,paid.trans credits⟩

end Kernel.Proofs.Direct.NicBar
