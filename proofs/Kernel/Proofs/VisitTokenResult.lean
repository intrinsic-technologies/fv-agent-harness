import Kernel.Proofs.VisitTokenPlan
import Kernel.Proofs.VisitTokenReceipt

namespace Kernel.Proofs.Direct.SlotModel.TokenRow
variable [Kernel.Proofs.NetworkConfig]

/-- The scheduler's saved service answer comes from the file read on this very trace. -/
theorem receiptPlan : ProcessSwitch.Token.Plan := by
  intro w e sig b j n ip entry call nr svc mapped
  obtain ⟨m,pos,path⟩ := metadataPlan entry call nr svc
  refine ⟨m,pos,path.weaken ?_⟩
  rintro _ d ⟨r,cost,hc,pick,res,keep,_,ev⟩
  refine ⟨r,cost,hc,pick,res,keep,?_⟩
  cases ev with
  | saved pre ent hist inp req mt body ret reply =>
    exact receipt entry call mapped pre ent hist inp req mt body ret reply

end Kernel.Proofs.Direct.SlotModel.TokenRow
