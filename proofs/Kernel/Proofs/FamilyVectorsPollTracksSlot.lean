import Kernel.Proofs.FamilyVectorsPollWriteRxCheck
import Kernel.Proofs.NicAdminMacCopySEntry

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem _root_.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.ATrackC.backed {w : InitialWorld} {C : Prop} {K D : Addr → Prop}
    {J : Addr → UInt8 → Prop} {n : Nat} {x : View} {Q : View → Prop}
    (h : HighCert.ATrackS w C K D J n x Q) :
    HighCert.ATrackS w C K D J n x (fun y => Q y ∧ Direct.HighCert.Backing x.ram y.ram) := by
  induction h with
  | done q => exact .done ⟨q,fun _ hp => hp⟩
  | @issue _ u _ _ op site ip g st tm _ ih =>
    exact .issue site ip g st tm fun sample => (ih sample).weaken fun _ r =>
      ⟨r.1,fun p hp => r.2 p (ProcRecovery.effectBacked u (op.eval u sample) p hp)⟩
  | @memory _ u _ _ op site pub slot off ip g jr st tm _ ih =>
    exact .memory site pub slot off ip g jr st tm fun sample => (ih sample).weaken fun _ r =>
      ⟨r.1,fun p hp => r.2 p (ProcRecovery.effectBacked u (op.eval u sample) p hp)⟩

tames_read SlotModel.Borrow.Poll.scanCertX
tames_read SlotModel.Borrow.Poll.AtRetryHandler.pollFrontAllX
tames_read SlotModel.Borrow.Poll.Scanned.writeTameX
end Kernel.Proofs.Direct.SlotModel.HighCert

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false

theorem scanCertS : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.scanCertX := @Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.scanCertX
theorem AtRetryHandler.pollFrontAllS : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.AtRetryHandler.pollFrontAllX :=
  @Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.AtRetryHandler.pollFrontAllX
theorem Scanned.writeTameS : type_of% @Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.writeTameX := @Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.writeTameX

theorem service_array {t : Addr} (st : Stack t) {n : Nat} (hn : n < 256) :
    ¬ (c6iMetalLayout.slotRange 0).contains (t - 344#64 + bump n) := by
  intro hp
  have a := st.arr_nat n (by omega)
  have := st.lo
  have := st.hi
  have hs := UserState.slot_high (s := 0) hp
  rw [a] at hs
  omega

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
