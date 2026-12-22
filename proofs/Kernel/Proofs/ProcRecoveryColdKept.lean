import Kernel.Proofs.ProcRecoveryColdValidate
import Kernel.Proofs.LoaderBoundaryColdValidate

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcRecovery.Cold
open X86.Machine Kernel.Spec Kernel.Spec.World Registry RoleLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {r : Role} {x y : View}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem validateEntry (hw : valid w) (c : Validating w r x y)
    (d : RoleData w (r.slot.val+1) y.ram) :
    PC.High.Guard w D J (validateLoadCost w r) y
      (fun t => RetainedElf w r x t ∧ ProcRecovery.Load.Entry t.ram 0x123ff50) := by
  have check := Cold.High.Validate.bootCovered (D := D) (J := J) hw c.caller c.module d.present
  unfold validateLoadCost
  refine (PC.High.Guard.present check d.present).bind ?_
  rintro z ⟨⟨ok,entry⟩,pres⟩
  have post := after_validation d ok pres
  have call := LoaderBoundary.Direction.enter_load ok.pc ok.result ok.sp (ok.bp.trans c.bp)
    (ok.bx.trans c.bx) (ok.r14.trans c.namePtr) post.code ok.valid ok.image post.layout
    post.counters.current post.memory post.rows pres
  exact PC.High.Guard.ofGuard (call.weaken fun _ h =>
    ⟨retained_elf c ok post h,entry.ready h⟩)

end Kernel.Proofs.Direct.ProcRecovery.Cold
