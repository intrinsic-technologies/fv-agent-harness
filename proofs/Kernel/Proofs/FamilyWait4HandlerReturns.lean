import Kernel.Proofs.FamilyWait4Effect

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.FamilyWait4 (Stack pushRam firstZombie anySelected noneResult freeRam
  pidAt stateAt Selected Below)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {J : Addr → UInt8 → Prop} {x : View} {S : Addr} {i : Fin 16}

def WaitDone (S : Addr) (z0 : View) (i : Fin 16) (z : View) : Prop :=
  (∃ found, Direct.FamilyWait4.Returned S z0 (noneResult found z0.regs[1]) (pushRam S z0) z) ∨
  (∃ k m, k < 16 ∧ stateAt z0.ram k = 3 ∧
    Direct.FamilyWait4.Returned S z0 ((pidAt m k).setWidth 64) (freeRam m k) z ∧
    Frame (fun p => ¬ Below S p ∧ ¬ (c6iMetalLayout.slotRange i).contains p) z0.ram m ∧
    UserRun.SlotBacked m i) ∨
  (∃ m, Direct.FamilyWait4.Returned S z0 0xfffffffffffffff2 m z ∧
    Frame (fun p => ¬ Below S p) z0.ram m)

theorem slot_notBelow (stack : Stack S) {k : Nat} (hk : k < 16) :
    Inside (fun p => ¬ Below S p) (Direct.FamilyWait4.slot k) (32/8) := by
  have e := Direct.FamilyWait4.slot_toNat hk
  refine ⟨by rw [e]; omega,by rw [e]; omega,fun p lo hi => ?_⟩
  unfold Below
  rw [e] at lo hi
  rcases stack with rfl | rfl | rfl <;> simp only [BitVec.reduceToNat] <;> omega

end Kernel.Proofs.Direct.SlotModel.SysTransition
