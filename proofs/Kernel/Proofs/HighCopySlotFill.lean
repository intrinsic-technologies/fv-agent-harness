import Kernel.Proofs.HighCopySlotLoop
import Kernel.Proofs.Fill

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Fill
structure Caller (s ret a : Addr) (n : Nat) (x : View) : Prop where
  pc : x.pc = 0x206ef0
  sp : x.regs[4] = s+8
  arg : x.regs[7] = a
  len : x.regs[2] = bump n
  area : n ≠ 0 → Inside Workspace a n
  stack : Inside Workspace s 16
  disjoint : n ≠ 0 → Separate s 16 a n
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (s+8) 64 = ret
end Fill

slot_rule Fill.ip206f00
slot_rule Fill.Caller.saved
slot_rule Fill.Caller.low
slot_rule Fill.entry
slot_rule Fill.cycle
slot_rule Fill.fill

namespace Fill
open Direct.Fill (Post Loop next cost)
variable {s ret a : Addr} {n : Nat} {x z : View}

theorem restore (h : Caller s ret a n x) (l : Loop x s a n n z) :
    Cert 2 z (Post s ret a n x) := by
  have pc : z.pc = 0x206f0c := l.pc.trans (by simp [next])
  apply (HighCopy.restore ip206f0c ip206f0d pc l.sp h.stack h.target h.fetch
    h.disjoint l.frame).weaken
  intro y r
  refine ⟨r.pc,r.sp,(r.regs 0 (by decide) (by decide)).trans l.ptr,
    (r.regs 1 (by decide) (by decide)).trans l.index,?_,?_,?_,?_,?_⟩
  · apply r.kept _ (by decide)
    intro j hj safe
    exact l.regs j hj (by simp at safe; simp [safe.1,safe.2.1,safe.2.2.1,safe.2.2.2])
  · exact fun ne => r.flags.trans (l.exit (by omega))
  · rw [r.flags]
    exact l.empty
  · rw [r.ram]
    exact l.filled
  · rw [r.ram]
    exact HighCopy.framed h.stack l.frame

end Fill

slot_rule Fill.run

theorem Fill.keep {n : Nat} {x : View} {Q : View → Prop} (path : Cert n x Q) :
    Cert n x fun y => Q y ∧ ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome := by
  induction path with
  | done h => exact .done ⟨h,fun _ hp => hp⟩
  | @issue _ z _ _ op site ip g _ ih =>
    refine .issue site ip g fun t => (ih t).weaken ?_
    rintro y ⟨post,keep⟩
    refine ⟨post,fun p hp => keep p ?_⟩
    change (peek ((op.eval z t).write.ram z.ram) p).isSome = true
    cases (op.eval z t).write with
    | none => exact hp
    | store a v => exact memStore_isSome _ _ _ _ hp

end Kernel.Proofs.Direct.SlotModel
