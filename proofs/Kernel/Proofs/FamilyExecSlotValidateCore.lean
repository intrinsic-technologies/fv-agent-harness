import Kernel.Proofs.NicAdminMacTrackSlot

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.SlotModel.HighCert (ATrackS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev ValidationTrack (w : InitialWorld) (i : Fin 16) (K D : Addr → Prop) :=
  ATrackS w (i ≠ 0) K D (SlotModel.UserCopy.Bulk.slotStores true i)

theorem scertPresentX {k : Nat} {x : View} {Q : View → Prop} (h : SlotModel.StackCopy.SCertX k x Q)
    (p : Direct.Present x.ram) :
    SlotModel.StackCopy.SCertX k x (fun y => Q y ∧ Direct.Present y.ram) := by
  induction h with
  | done q => exact .done ⟨q,p⟩
  | @issue _ u _ _ op site ip g safe tame _ ih =>
    exact .issue site ip g safe tame fun sample =>
      ih sample fun a ha => effectBacked u (op.eval u sample) a (p a ha)

theorem branchS {w : InitialWorld} {i : Fin 16} {K D : Addr → Prop} {x : View}
    {c : Prop} [Decidable c] {a k l : Nat} {P Q R : View → Prop}
    (h : ValidationTrack w i K D a x (fun y => P y ∧ c ∨ Q y ∧ ¬ c))
    (yes : ∀ y, P y → ValidationTrack w i K D k y R)
    (no : ∀ y, Q y → ValidationTrack w i K D l y R) :
    ValidationTrack w i K D (a + if c then k else l) x R := by
  by_cases hc : c
  · rw [ite_eq_left hc]
    refine ATrackS.bind h fun y hy => ?_
    exact yes y (hy.resolve_right (fun bad => bad.2 hc)).1
  · rw [ite_eq_right hc]
    refine ATrackS.bind h fun y hy => ?_
    exact no y (hy.resolve_left (fun bad => hc bad.2)).1

end Kernel.Proofs.Direct.ProcRecovery.Validate
