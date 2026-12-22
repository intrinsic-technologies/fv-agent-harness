import Kernel.Proofs.SlotCopyOutEntry
import Kernel.Proofs.SlotCopyResult
import Kernel.Proofs.SysTransitionCopyOutEntry
import Kernel.Proofs.FamilyWait4RxCheckCode
import Kernel.Proofs.FamilyWait4CopyTrack

namespace Kernel.Proofs.Direct.SlotModel.FamilyWait4
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {S : Addr} {k : Nat} {i : Fin 16}

theorem copyOutWait {w : InitialWorld} {C : Prop} {K : Addr → Prop} {J : Addr → UInt8 → Prop}
    {m : Ram} {va : Addr} (hw : valid w) :
    ∃ n, ∀ {v z : View}, Direct.FamilyWait4.Stack S → Direct.FamilyWait4.AtCopy S k v z →
      v.regs[15] = va → v.regs[12] = Transport.proc KernelLinkMap.pinned i →
      Direct.UserMap.LayoutWords z.ram → Frame (SlotInit.pages i) m z.ram →
      (Direct.UserCopy.Access.result m true i va 4 = 0 →
        UserState.Tree z.ram i ∧ UserRun.SlotBacked z.ram i ∧ Direct.Present z.ram) →
      (Direct.UserCopy.Access.result m true i va 4 = 0 →
        ∀ a v, HighCopy.RxLog z.ram i va (S - 52) 4 a v → J a v) → (C → i ≠ 0) →
      (∀ p, K p → ¬ StackCopy.KStack p) → (∀ p, K p → p.toNat < 2^32) →
      (∀ n, n < 4 → ¬ K (S - 52 + bump n)) →
      HighCert.ATrackC w C K (fun _ => False) J (n+1) z
        (Direct.UserCopy.Bulk.Result true i va (S - 52) 4 (S - 168) 0x201ccc z) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyOutEntry hw m i va 4
  refine ⟨n,?_⟩
  intro v z stack atc hva proc layout fr bufs logs ci away low qk
  subst hva
  have hu : Direct.UserCopy.Bulk.user (!true) z = S - 52 := by
    simp [Direct.UserCopy.Bulk.user,atc.dx]
  refine run (copyRequest stack atc proc layout fr) (fun _ good => ?_) (fun _ good => logs good) ci
    ?_ away low qk (fun _ _ => ?_) ?_
  · obtain ⟨tree,backed,present⟩ := bufs good
    rw [hu]
    obtain ⟨blo,bup,_⟩ := c6iMetalLayout_slotBounds i
    rcases stack with rfl | rfl | rfl <;>
    · refine ⟨tree,backed,HighCopy.low_read ((Direct.FamilyWait4.stackWs (by decide)
        (by decide)).mono fun _ h => .inl h) present,?_,by decide,?_,fun h => absurd h (by decide)⟩
      · intro j hj d
        have h4 : (4 : Addr).toNat = 4 := rfl
        rw [h4] at hj
        unfold Direct.HighCert.Dma bump at d
        rw [addr_sum _ _ (by simp; omega)] at d
        simp at d
        omega
      · show Separate (c6iMetalLayout.slotRange i).base (c6iMetalLayout.slotRange i).size _ _
        unfold Separate
        simp only [BitVec.reduceSub,BitVec.reduceToNat]
        omega
  · intro _ j hj
    have h4 : (4 : Addr).toNat = 4 := rfl
    rw [h4] at hj
    apply SysTransition.low_private
    rcases stack with rfl | rfl | rfl <;>
    · unfold bump
      rw [addr_sum _ _ (by simp; omega)]
      simp
      omega
  · intro j hj key
    have h4 : (4 : Addr).toNat = 4 := rfl
    rw [h4] at hj
    rw [payload_iff hw] at key
    rcases stack with rfl | rfl | rfl <;>
    · unfold bump at key
      rw [addr_sum _ _ (by simp; omega)] at key
      simp at key
      omega
  · rw [atc.dx]
    exact Kernel.Proofs.Direct.SlotModel.SysTransition.rxOut_low (by rcases stack with rfl | rfl | rfl <;> decide)

theorem copySpace (stack : Direct.FamilyWait4.Stack S) : Direct.UserCopy.Bulk.Space (S - 168) := by
  rcases stack with rfl | rfl | rfl <;> exact ⟨by decide,by decide,by decide⟩

end Kernel.Proofs.Direct.SlotModel.FamilyWait4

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

theorem atCopyX (stack : Stack S) (hk : k < 16) (ip : x.pc = 0x201c50) (sp : x.regs[4] = S)
    (caller : Inside Inputs (x.regs[7] + 0x2b4) 4)
    (some : firstZombie (pushRam S x) x.regs[7] x.regs[6] 16 0 = .some k)
    (nz : x.regs[2] ≠ 0) :
    StackCopy.SCertX (17 + Direct.FamilyWait4.loopCost (pushRam S x) x.regs[7] x.regs[6] 16 0 + 10) x
      (fun z => ∃ w', AtZombie S k x (pushRam S x) w' ∧ AtCopy S k w' z) :=
  StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.SCert.bind
    (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FamilyWait4.bodyZombie stack ip sp caller some)
    fun w' a => StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.SCert.weaken (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FamilyWait4.copyCall stack hk a.pc a.sp
      a.bp a.bx (by rw [a.r15]; exact nz)) fun z atc => ⟨w',a,atc⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
