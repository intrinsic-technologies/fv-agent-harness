import Kernel.Proofs.ProcRecoveryLoadMapCall
import Kernel.Spec.Guarantees.ProcessView.Steps

namespace Kernel.Proofs.Direct.ProcessLaunch
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees
open SlotMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {m : Ram} {s : Fin 16} {a x : Addr}

theorem tableWord (h : WordAt m a x) : ProcessView.TableWord m a x := by
  refine ⟨h.value, ?_⟩
  intro i hi
  change (peek m _).isSome
  rw [h i hi]
  rfl

theorem linkValue (s : Fin 16) {p : Nat} (hp : p < 67) :
    link s p = c6iMetalLayout.slotPml4 s + BitVec.ofNat 64 (4096*p+39) := by
  have align := (table_geometry s hp).2.1
  have low : (table s p).extractLsb' 0 12 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb', align]
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  change table s p ||| 0x27 = table s p + 0x27
  bv_kernel

theorem directory (h : UserState.Tree m s) (j : Nat) (hj : j < 32) :
    ProcessView.TableWord m (c6iMetalLayout.slotPml4 s + BitVec.ofNat 64 (0x2000+8*j))
      (c6iMetalLayout.slotPml4 s + BitVec.ofNat 64 (0x3027+4096*j)) := by
  let i : Fin 512 := ⟨j,by omega⟩
  have w := h.head (p := 2) (by decide) i
  have next : nextPage 2 i = some (3+j) := by simp [nextPage,i,hj]
  rw [UserState.header,initialWord,next] at w
  change WordAt m (cell s 2 i) (link s (3+j)) at w
  rw [linkValue s (by omega),cell,table,BitVec.add_assoc,← BitVec.ofNat_add,
    show 4096*(3+j)+39 = 0x3027+4096*j by omega] at w
  exact tableWord w

theorem pml (h : UserState.Tree m s) :
    ProcessView.TableWord m (c6iMetalLayout.slotPml4 s) (c6iMetalLayout.slotPml4 s + 0x1027) := by
  have w := h.supervisor.root
  rw [linkValue s (by decide)] at w
  change WordAt m (c6iMetalLayout.slotPml4 s + 0#64 + 0#64) _ at w
  rw [BitVec.add_zero, BitVec.add_zero] at w
  exact tableWord w

theorem pdpt (h : UserState.Tree m s) :
    ProcessView.TableWord m (c6iMetalLayout.slotPml4 s + 0x1020)
      (c6iMetalLayout.slotPml4 s + 0x2027) := by
  have w := h.head (p := 1) (by decide) 4
  change WordAt m (cell s 1 4) (link s 2) at w
  rw [linkValue s (by decide),cell,table,BitVec.add_assoc,← BitVec.ofNat_add] at w
  exact tableWord w

open UserMap Kernel.Spec.PageTable Kernel.Spec.Elf

def ExactPages (m : Ram) (s : Fin 16) (elf : ByteArray) : Prop :=
  ∀ va, Small va → (Mapped m s va ↔ ProcessView.Present elf ((va.toNat-USER_VA_BASE)/4096))

variable {elf : ByteArray} {va : Addr}

theorem missing (h : UserState.Tree m s) (sm : Small va) (no : ¬ Mapped m s va) :
    WordAt m (pte s va) 0 := by
  exact (h.leaf4K (dir va) (idx va) sm.dir_lt).resolve_right no

theorem pteEq (s : Fin 16) (sm : Small va) :
    pte s va = c6iMetalLayout.slotPml4 s +
      BitVec.ofNat 64 (0x3000+8*((va.toNat-USER_VA_BASE)/4096)) := by
  have := (c6iMetalLayout_slotTables.2.2.2.2.1 s).2
  have hi := sm.2
  unfold USER_VA_BASE
  rw [addr_eq, sm.pte_nat, addr_sum _ _ (by omega)]
  omega

theorem frameEq (s : Fin 16) (sm : Small va) :
    frameBase s va ||| 0x67 = c6iMetalLayout.slotBase s +
      BitVec.ofNat 64 (4096*((va.toNat-USER_VA_BASE)/4096)+0x67) := by
  have align := (sm.frame_inside s).1
  have low : (frameBase s va).extractLsb' 0 12 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb', align]
  have setBits : frameBase s va ||| 0x67 = frameBase s va + 0x67 := by bv_kernel
  rw [setBits,BitVec.ofNat_add,← BitVec.add_assoc]
  apply congrArg (· + (0x67 : Addr))
  have bound : (c6iMetalLayout.slotBase s).toNat + c6iMetalLayout.slotSize s ≤ 2^38 :=
    (c6iMetalLayout_slotBounds s).2.1
  have hi := sm.2
  unfold USER_VA_BASE
  rw [addr_eq, sm.frame_nat, addr_sum _ _ (by omega)]
  omega

theorem window (space : ProcRecovery.Load.Space s m) (pages : ExactPages m s elf) :
    ProcessView.InitialWindow m s elf := by
  refine ⟨pml space.tree, pdpt space.tree, directory space.tree, ?_, ?_⟩
  · intro j hj
    let v := BitVec.ofNat 64 (USER_VA_BASE + 4096*j)
    have nv : v.toNat = USER_VA_BASE + 4096*j := addr_nat (by unfold USER_VA_BASE; omega)
    have sm : Small v := by unfold Small; rw [nv]; unfold USER_VA_BASE; omega
    have off : (v.toNat-USER_VA_BASE)/4096 = j := by rw [nv]; omega
    have ok := pages v sm
    have loc := pteEq s sm
    have value := frameEq s sm
    rw [off] at ok loc value
    constructor
    · intro yes
      have w := ok.mpr yes
      rw [Mapped,loc,value] at w
      exact tableWord w
    · intro no
      have w := missing space.tree sm (fun p => no (ok.mp p))
      rw [loc] at w
      exact tableWord w
  · intro j hj present
    let v := BitVec.ofNat 64 (USER_VA_BASE+j)
    have nv : v.toNat = USER_VA_BASE+j := addr_nat (by unfold USER_VA_BASE; omega)
    have sm : Small v := by unfold Small; rw [nv]; unfold USER_VA_BASE; omega
    have ok := pages v sm
    rw [nv,Nat.add_sub_cancel_left] at ok
    have w := (ok.mpr present).byte sm space.tree.holds
    have offset : v - 0x100000000 = BitVec.ofNat 64 j := by
      unfold v USER_VA_BASE
      rw [BitVec.ofNat_add]
      bv_kernel
    rw [nv, offset] at w
    exact ⟨w,space.backed _ (userByteAddress_in_slot w)⟩

end Kernel.Proofs.Direct.ProcessLaunch
