import Kernel.Proofs.SysTransitionAccessStack
import Kernel.Proofs.SysTransitionReadSegments

set_option maxRecDepth 100000

namespace Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec
set_option autoImplicit false

theorem Fill.keep {n : Nat} {x : View} {Q : View → Prop} (path : StackCopy.SCert n x Q) :
    StackCopy.SCert n x fun y => Q y ∧ ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome := by
  induction path with
  | done h => exact .done ⟨h,fun _ hp => hp⟩
  | @issue _ z _ _ op site ip g safe tm _ ih =>
    refine .issue site ip g safe tm fun t => (ih t).weaken ?_
    rintro y ⟨post,keep⟩
    refine ⟨post,fun p hp => keep p ?_⟩
    change (peek ((op.eval z t).write.ram z.ram) p).isSome = true
    cases (op.eval z t).write with
    | none => exact hp
    | store a v => exact memStore_isSome _ _ _ _ hp

end Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open _root_.Kernel.Proofs.Direct.SlotModel.SysRead
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {s ret : Addr} {x y z : View} {file : Bool} {i : Fin 16}

theorem call_access (st : SysRead.Stack s) (pc : x.pc = accessPC file) (sp : x.regs[4] = s) :
    StackCopy.SCert 6 x (SysRead.Called file s x) := by
  have room : Inside Workspace (s-8) 8 := st.below 8 (by decide)
  have e8 : (s-8).toNat = s.toNat-8 := st.sub_nat 8 (by decide)
  have lo := st.lo
  have hi := st.hi
  have b1 : 0x1220000 ≤ (s-8).toNat := by omega
  have b2 : (s-8).toNat + 8 ≤ 0x1240000 := by omega
  apply StackCopy.SCert.atPc pc
  cases file
  case' false =>
    s_step ip2025d5 with []
    s_step ip2025d8 with []
    s_step ip2025db with []
    s_step ip2025de with []
    s_step ip2025e1 with []
    refine StackCopy.Rules.callAt ip2025e6 0x205890 0x2025eb (by decide) rfl (by decide) rfl
      ?_ ?_ ?_ ?_
    · simpa [View.sp,View.reg,Vector.getElem_set,sp] using room
    · simpa [View.sp,View.reg,Vector.getElem_set,sp] using b1
    · simpa [View.sp,View.reg,Vector.getElem_set,sp] using b2
  case' true =>
    s_step ip202695 with []
    s_step ip202698 with []
    s_step ip20269b with []
    s_step ip20269e with []
    s_step ip2026a1 with []
    refine StackCopy.Rules.callAt ip2026a6 0x205890 0x2026ab (by decide) rfl (by decide) rfl
      ?_ ?_ ?_ ?_
    · simpa [View.sp,View.reg,Vector.getElem_set,sp] using room
    · simpa [View.sp,View.reg,Vector.getElem_set,sp] using b1
    · simpa [View.sp,View.reg,Vector.getElem_set,sp] using b2
  all_goals
    apply StackCopy.SCert.done
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp [View.put,View.sp,View.reg,sp,afterAccess]

end Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
stack_read SysRead.access
stack_read SysRead.guard
end Kernel.Proofs.Direct.SlotModel.StackCopy
