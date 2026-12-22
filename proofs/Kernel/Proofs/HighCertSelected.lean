import Kernel.Proofs.HighCertSession
import Kernel.Proofs.SlotModelHandlers
import Kernel.Proofs.HighCertBulkPlan
import Kernel.Proofs.SlotModelSelected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.UserCopy.Bulk (user)
open SlotModel.UserCopy.Bulk (slotStores Low Request)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i j : Nat} {b c : PlatformState} {t u : Fin 16} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {m : Ram} {wr : Bool} {va len s ret q : Addr}

theorem KernelSecure.selected (path : Span e sig (KernelSecure D J w e sig) i b j c)
    (sel : Selected w e t b) (ready : SlotModel.Ready w e c) (state : KernelState c)
    (keep : Kept b c) (data : DataKept b c) (image : UserState.Image c.cpu.external) :
    Selected w e t c :=
  ⟨ready,state,sel.system.transfer keep.regs,image,keep.root.trans sel.root,
    KernelSecure.memory path keep sel.memory,by rw [data.debugctl]; exact sel.off⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem BulkActual.lowTables (post : BulkActual w wr u va q len s ret (view b) c)
    (hw : valid w) (req : Request m wr u va len s ret (view b))
    (low : len ≠ 0 → Direct.UserCopy.Access.result m wr u va len = 0 → Low u q len s b.cpu.external) :
    Frame BootPT.area b.cpu.external c.cpu.external := by
  intro p hp
  have stable : Resume.StableByte w p := Inputs.stable hw (by grind only [Direct.Inputs])
  have safe : ¬ Direct.UserCopy.Bulk.scratch s p := by
    have := req.lower.1
    have := req.hi
    unfold BootPT.area at hp
    unfold Direct.UserCopy.Bulk.scratch Window
    omega
  by_cases bad : len = 0 ∨ c.cpu.GPR[0] ≠ 0
  · exact post.unchanged bad _ ⟨stable,safe⟩
  have ok : c.cpu.GPR[0] = 0 := Classical.byContradiction fun ne => bad (.inr ne)
  have success := (Direct.UserCopy.Access.result_frame req.frame wr va len).symm.trans
    (post.result.symm.trans ok)
  have limit := (low (fun z => bad (.inl z)) success).high
  apply post.frame p
  refine ⟨stable,safe,?_⟩
  unfold BootPT.area at hp
  cases wr
  · change ¬ Window q.toNat len.toNat p
    unfold Window
    omega
  · intro hit
    have := UserState.slot_high (s := u) (p := p) hit
    omega

end Kernel.Proofs.Direct.SlotModel.HighCert
