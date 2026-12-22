import Kernel.Proofs.ProcRecoveryLoadFrame
import Kernel.Proofs.UserMapRunPage
import X86Proofs.Refine.Lemma.Norm

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def stackPage (j : Nat) : Addr := BitVec.ofNat 64 (0x103ef0000 + 4096*j)

structure StackPages (i : Fin 16) (k : Nat) (m : Ram) : Prop where
  bound : k ≤ 256
  done : ∀ j, j < k → Mapped m i (stackPage j)
  empty : ∀ j, k ≤ j → j < 256 → WordAt m (pte i (stackPage j)) 0

variable {i : Fin 16} {k j : Nat} {m n : Ram} {s src info sp ret : Addr} {x y : View}

theorem stackPage_nat (h : j ≤ 256) : (stackPage j).toNat = 0x103ef0000 + 4096*j :=
  addr_nat (n := 0x103ef0000 + 4096*j) (by omega)

theorem stack_small (h : j < 256) : Small (stackPage j) := by
  have := stackPage_nat (j := j) (by omega)
  unfold Small
  omega

theorem stack_aligned (h : j < 256) : (stackPage j).toNat % 4096 = 0 := by
  rw [stackPage_nat (by omega)]
  omega

theorem stack_next (j : Nat) : stackPage j + 4096#64 = stackPage (j+1) := by
  have e : 0x103ef0000 + 4096*j + 4096 = 0x103ef0000 + 4096*(j+1) := by omega
  exact (bump_add (0x103ef0000 + 4096*j) 4096).trans (congrArg bump e)

theorem stack_branch (hj : j < 256) :
    condHolds 7 (cmpSpec (stackPage j + 0xfffffffffffff000#64) 0x103feefff) = false := by
  have pos : (stackPage j).toNat = 0x103ef0000 + 4096*j := stackPage_nat (by omega)
  have cmp : ∀ a b : Addr, condHolds 7 (cmpSpec a b) = false ↔ a.toNat ≤ b.toNat := by
    intro a b
    rw [condHolds_7,cmpSpec_CF,cmpSpec_ZF,toNat_lt_or_beq]
    simp
  rw [cmp]
  have minus : stackPage j + 0xfffffffffffff000#64 = stackPage j - 4096#64 := by
    simp [BitVec.sub_eq_add_neg]
  rw [minus,BitVec.toNat_sub_of_le (by apply BitVec.le_def.mpr; simp; omega)]
  simp only [BitVec.reduceToNat]
  omega

theorem stack_exit :
    condHolds 7 (cmpSpec (stackPage 256 + 0xfffffffffffff000#64) 0x103feefff) = true :=
  by decide +kernel

theorem stack_pte (i : Fin 16) (hj : j < 256) :
    (pte i (stackPage j)).toNat = (c6iMetalLayout.slotPml4 i).toNat + 0x3000 +
      8 * (0x3ef0 + j) := by
  rw [(stack_small hj).pte_nat,stackPage_nat (by omega)]
  omega

theorem StackPages.loaded (h : ProcRecovery.Load.Caller i s src info x)
    (frame : Frame (ProcRecovery.Load.outside i s) x.ram n)
    (prior : SlotInit.Installed i x.ram) : StackPages i 0 n := by
  refine ⟨by decide,fun _ hj => by omega,?_⟩
  intro j _ hj
  have := stackPage_nat (j := j) (by omega)
  exact ProcRecovery.Load.upper_free h frame prior (by omega) (by omega)

theorem StackPages.frame (p : StackPages i k m) (f : Frame (SlotInit.pages i) m n) :
    StackPages i k n := by
  refine ⟨p.bound,?_,?_⟩
  · intro j hj
    exact (p.done j hj).frame (stack_small (by have := p.bound; omega)) f
  · intro j lo hj
    exact (p.empty j lo hj).frame f ((stack_small hj).pte_area i).byte

theorem StackPages.cost (p : StackPages i k m) (h : k < 256) :
    mapCost m i (stackPage k) = 2108 := by
  simp [mapCost,(p.empty k (Nat.le_refl _) h).read]

theorem stack_far (i : Fin 16) (hk : k < j) (hj : j < 256) :
    Separate (pte i (stackPage k)) 8 (pte i (stackPage j)) 8 := by
  have := stack_pte i (j := k) (by omega)
  have := stack_pte i hj
  have := ((stack_small hj).pte_write i).1
  unfold Separate
  omega

theorem StackPages.advance (p : StackPages i k x.ram) (h : k < 256)
    (post : MapPost i (stackPage k) sp ret x y) : StackPages i (k+1) y.ram := by
  refine ⟨h,?_,?_⟩
  · intro j hj
    by_cases eq : j = k
    · subst j; exact post.mapped
    exact post.prior _ (stack_small (by omega)) (p.done _ (by omega))
  · intro j lo hj
    have old := p.empty j (by omega) hj
    have tmp : WordAt (updatedTable i (stackPage k) x.ram) (pte i (stackPage j)) 0 := by
      unfold updatedTable
      split
      · exact old.past _ _ (stack_far i lo hj)
      · exact old
    exact tmp.frame post.toPageEffects.pages ((stack_small hj).pte_area i).byte

end Kernel.Proofs.Direct.RoleLoader
