import Kernel.Proofs.FamilyVectorIOPlanPost
import Kernel.Proofs.FamilyVectorIOPlanExit
import Kernel.Proofs.FamilyVectorIOPlanSeg

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {i : Fin 16} {t ret acc : Addr} {k j : Nat} {x : View} {c f : PlatformState}

structure AtExit (t ret : Addr) (x g : View) : Prop where
  pc : g.pc = 0x20299f
  sp : g.regs[4] = t+64
  words : UserCopy.Words (t+328) ret x g.ram
  unt : Frame (Untouched t) x.ram g.ram

theorem nextEntry (t : Addr) (k : Nat) : t+64+bump (16*k)+8+16 = t+64+bump (16*(k+1))+8 := by
  rw [show 16*(k+1) = 16*k+16 by omega,← bump_add,show bump 16 = 16#64 from rfl]
  generalize bump (16*k) = X
  bv_omega

theorem nextCount (v : Addr) (k : Nat) : v - bump k - 1 = v - bump (k+1) := by
  rw [← bump_next]
  generalize bump k = X
  bv_omega

theorem moreLeft (v : Addr) (k : Nat) (lt : k < v.toNat) (rest : v - bump k - 1 ≠ 0) :
    k+1 < v.toNat := by
  rw [nextCount] at rest
  rcases Nat.lt_or_ge (k+1) v.toNat with h | h
  · exact h
  · exfalso
    apply rest
    rw [show k+1 = v.toNat by omega]
    simp [bump]

abbrev Kept56 (t q : Addr) : Prop := Above t q ∧ ¬ Window (t.toNat+56) 8 q

theorem Env.kept56 (env : Env i t x) {q : Addr} (lo : t.toNat+64 ≤ q.toNat)
    (hi : q.toNat < t.toNat+384) : Kept56 t q := by
  have := env.hi
  exact ⟨⟨lo,by omega⟩,fun win => by unfold Window at win; omega⟩

theorem Env.savesIn (env : Env i t x) {y y' : View} (fr : Frame (Kept56 t) y.ram y'.ram)
    (words : UserCopy.Words (t+328) ret x y.ram) : UserCopy.Words (t+328) ret x y'.ram := by
  have := env.lo
  have := env.hi
  have b : (t+328).toNat = t.toNat+328 := addr_sum _ 328 (by omega)
  refine words.frame ⟨by omega,by omega,fun p l u => by unfold Direct.Workspace; omega⟩
    (fr.mono fun q hq => ?_)
  unfold Window at hq
  rw [b] at hq
  exact env.kept56 (by omega) (by omega)

end Kernel.Proofs.Direct.SlotModel.VectorIO
