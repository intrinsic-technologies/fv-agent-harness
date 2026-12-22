import Kernel.Proofs.FamilyWait4Effect

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.FamilyWait4 (Stack pushRam firstZombie AtZombie AtFree AtCopy Saved saved_push
  freeRam pidAt Below)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View} {S : Addr} {k : Nat} {i : Fin 16}

theorem present_push (x : View) (h : Direct.Present x.ram) : Direct.Present (pushRam S x) := by
  intro p hp
  unfold pushRam
  iterate 8 apply memStore_isSome
  exact h p hp

theorem present_stores {m : Ram} (h : Direct.Present m) (a : BitVec 32) (b c : Addr) :
    Direct.Present (memStore (memStore (memStore m (S - 52) a) (S - 80) b) (S - 96) c) := by
  intro p hp
  iterate 3 apply memStore_isSome
  exact h p hp

theorem scratch_below (stack : Stack S) {p : Addr}
    (h : Direct.UserCopy.Bulk.scratch (S - 168) p) : Below S p := by
  unfold Direct.UserCopy.Bulk.scratch Window at h
  unfold Below
  rcases stack with rfl | rfl | rfl <;> simp only [BitVec.reduceToNat,BitVec.reduceSub] at h ⊢ <;>
    omega

theorem copy_sp (stack : Stack S) : S - 168 + 80 = S - 88 := by
  rcases stack with rfl | rfl | rfl <;> decide

theorem copyFacts (stack : Stack S) {w' z : View} (a : AtZombie S k x (pushRam S x) w')
    (atc : AtCopy S k w' z) :
    Frame (fun p => ¬ Below S p) x.ram z.ram ∧ Saved S x z.ram ∧
      (Direct.Present x.ram → Direct.Present z.ram) := by
  rw [atc.ram,a.ram]
  exact ⟨(Direct.FamilyWait4.push_frame stack x).trans (Direct.FamilyWait4.stores_frame stack _ _ _ _),
    Direct.FamilyWait4.saved_stores stack (saved_push stack x) _ _ _,
    fun h => present_stores (present_push x h) _ _ _⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
