import Kernel.Proofs.UserCopyRunSlotSuccess
import Kernel.Proofs.HighCopySlot
import Kernel.Proofs.UserCopyPrivate

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace HighCert

inductive PTrack (C : Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → PTrack C D J 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      SlotModel.Site pc op → x.pc = pc → op.guard x →
      (∀ sample, PTrack C D J n ((op.eval x sample).apply x) Q) → PTrack C D J (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → (C → ∀ y, SlotModel.SysTransition.PrivateLocal op y) →
      x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample, PTrack C D J n ((op.eval x sample).apply x) Q) → PTrack C D J (n+1) x Q

end HighCert

namespace SlotModel.SysTransition

theorem store8X_private (p : Addr) (rex : UInt8) (r : BitVec 3) (am : AddrMode) (x : View)
    (off : ∀ i, i < 1 → ¬ Kernel.Spec.PageTable.privatePage.contains (p + bump i)) :
    _root_.Kernel.Proofs.Direct.SlotModel.SysTransition.PrivateLocal
      (_root_.Kernel.Proofs.Direct.SlotModel.HighCert.Form.store8X p rex r am) x := by
  intro m fr g
  change _root_.Kernel.Proofs.Direct.SlotModel.HighCert.Store x.ram
    (x.ea am (3+am.tail.length)) p 1 at g
  exact ⟨_root_.Kernel.Proofs.Direct.SlotModel.SysTransition.region_private g off fr,fun _ => rfl⟩

end SlotModel.SysTransition

slot_rule HighCert.PTrack.track
slot_rule HighCert.PTrack.ofDirect
slot_rule HighCert.PTrack.bind
slot_rule HighCert.PTrack.weaken
slot_rule HighCert.PTrack.iterate
slot_rule HighCert.PTrack.atPc
slot_rule HighCopy.copy_cycle_private
slot_rule HighCopy.memcpy_ptrack
slot_rule UserCopy.Bulk.Calling.invokePrivate
slot_rule UserCopy.Bulk.cyclePrivate
slot_rule UserCopy.Bulk.Progress.runPrivate
slot_rule UserCopy.Bulk.Progress.donePrivate
slot_rule UserCopy.Bulk.loopPrivate
slot_rule UserCopy.Bulk.successPrivate

end Kernel.Proofs.Direct.SlotModel
