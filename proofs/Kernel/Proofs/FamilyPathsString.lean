import Kernel.Proofs.FamilyPathsCopyLoop

namespace Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserCopy.Str (Post Outcome Leave)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {i : Fin 16} {s ret : Addr} {x : View}

theorem Caller.zeroK (c : SlotModel.UserCopy.Str.Caller i s ret x)
    (empty : x.regs[1] = 0) : SCert (12+8) x (Post i s ret x) := by
  have lo := c.data.lo
  have hi := c.high
  have sub := c.toBounds.sub
  refine (startK c.pc c.sp c.area (by omega) (by omega)).bind ?_
  intro y h
  have stop : Leave s 0xffffffffffffffea y y :=
    ⟨h.pc.trans (ite_eq_left empty),h.sp,h.result,rfl⟩
  have state : Direct.UserCopy.Str.State i s ret x 0 y.ram := by
    refine ⟨⟨Nat.zero_le _,?_,fun _ lt => by omega⟩,?_,?_⟩
    · rw [h.mem]
      refine (SlotModel.UserCopy.Str.frame c.area x).mono ?_
      intro p hp
      have off := hp.1
      unfold Direct.UserCopy.Str.scratch Window at off
      unfold Window
      omega
    · rw [h.mem,Direct.UserCopy.Str.localFrame,word64_at]
    · rw [h.mem]
      exact SlotModel.UserCopy.Str.words c.area c.fetch
  have full : Outcome i x x.regs[1].toNat 0xffffffffffffffea := by
    apply Outcome.full
    intro l lt
    simp [empty] at lt
  rw [empty] at full
  exact Caller.returned c state stop full

theorem copyTame (c : SlotModel.UserCopy.Str.Caller i s ret x) (slot : C → i ≠ 0)
    (kfree : ∀ q, K q → ¬ KStack q)
    (away : ∀ l, l < x.regs[1].toNat → ¬ K (x.regs[6] + bump l)) :
    ∃ n, 0 < n ∧ HighCert.ATrackT C K D J n x (Post i s ret x) := by
  by_cases zero : x.regs[1] = 0
  · exact ⟨20,by decide,HighCert.ATrackT.ofStack (Caller.zeroK c zero) kfree⟩
  have lt : 0 < x.regs[1].toNat :=
    Nat.pos_of_ne_zero fun eq => zero (BitVec.eq_of_toNat_eq eq)
  have lo := c.data.lo
  have hi := c.high
  obtain ⟨n,run⟩ := tameLoop (j := 0) (D := D) (J := J) c slot kfree away
    x.regs[1].toNat lt (by omega)
  exact ⟨(12+8)+n,by omega,(HighCert.ATrackT.ofStack
    (Caller.enterK c zero (by omega) (by omega)) kfree).bind fun _ h => run h⟩

end Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str
