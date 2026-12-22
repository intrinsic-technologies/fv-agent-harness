import Kernel.Proofs.ProcessPipeUnselectedRegularPlan
import Kernel.Proofs.ProcessOutVectorCount

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192

theorem scalarCountPlan : ProcessOutside.ScalarCountPlan := by
  intro w e sig a i sp ret k C d o he hw ci src fd slot kind ready seg kc
  obtain ⟨m,pos,plan⟩ := regularWritePlan (sig := sig) (u := k) (f := d) (o := o)
    he hw ci src fd slot kind ready seg kc
  refine ⟨m,pos,(plan.weaken ?_).map ?_⟩
  · intro _ _ out
    exact ⟨out.1,out.2.2⟩
  intro t b c obs _ step
  have code := CodeCheck.dropRx step
  exact ⟨⟨code.control,⟨fun q v mem hp => code.check.1.1 q v mem hp.1.phys,code.check.1.2⟩,
    code.check.2⟩,code.skip⟩

end Kernel.Proofs.Direct.ProcessPipeCall
