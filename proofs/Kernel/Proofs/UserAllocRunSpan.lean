import Kernel.Proofs.UserAllocRunCursor
import Kernel.Proofs.UserAllocRunRound

namespace Kernel.Proofs.Direct.UserAlloc
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def indexOf4K (a : Addr) := (a.toNat - 0x100000000) / 4096
def indexOf2M (a : Addr) := (a.toNat - 0x200000000) / 0x200000

structure Span (cursor : Nat → Addr) (limit : Nat) (a n : Addr) (i stop : Nat) : Prop where
  le : i ≤ stop
  bound : stop ≤ limit
  va : a = cursor i
  finish : n + a = cursor stop

variable {a n : Addr} {s : Fin 16}

theorem span4K (lo : 0x100000000 ≤ a.toNat) (al : a.toNat % 4096 = 0)
    (len : n.toNat % 4096 = 0) (hi : a.toNat + n.toNat ≤ 0x104000000) :
    Span cursor4K 16384 a n (indexOf4K a) (indexOf4K (n+a)) := by
  have plus : (n+a).toNat = n.toNat + a.toNat := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
  have bound : indexOf4K (n+a) ≤ 16384 := by unfold indexOf4K; omega
  have le : indexOf4K a ≤ indexOf4K (n+a) := by unfold indexOf4K; omega
  refine ⟨le,bound,?_,?_⟩
  · rw [addr_eq,cursor4K_nat (Nat.le_trans le bound),indexOf4K]
    omega
  · rw [addr_eq,cursor4K_nat bound,indexOf4K]
    omega

theorem span2M (lo : 0x200000000 ≤ a.toNat) (al : a.toNat % 0x200000 = 0)
    (len : n.toNat % 0x200000 = 0) (hi : a.toNat + n.toNat ≤ 0x200000000 + hugeBytes s) :
    Span cursor2M (UserImage.hugePages s) a n (indexOf2M a) (indexOf2M (n+a)) := by
  have size : hugeBytes s ≤ 32 * 2^30 := Nat.min_le_left _ _
  have plus : (n+a).toNat = n.toNat + a.toNat := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
  have bound : indexOf2M (n+a) ≤ UserImage.hugePages s := by
    unfold indexOf2M UserImage.hugePages hugePageSize
    omega
  have le : indexOf2M a ≤ indexOf2M (n+a) := by unfold indexOf2M; omega
  have cap := Nat.le_trans bound (UserImage.hugePages_bound s)
  refine ⟨le,bound,?_,?_⟩
  · rw [addr_eq,cursor2M_nat (Nat.le_trans le cap),indexOf2M]
    omega
  · rw [addr_eq,cursor2M_nat cap,indexOf2M]
    omega

theorem munmapSpan4K (sm : UserMap.Small a) (al : a.toNat % 4096 = 0)
    (nz : n ≠ 0) (hi : a.toNat + n.toNat ≤ 0x104000000) :
    Span cursor4K 16384 a (pageUp n) (indexOf4K a) (indexOf4K (pageUp n+a)) := by
  obtain ⟨_,len,bound⟩ := pageUp_range sm al nz hi
  exact span4K sm.1 al len bound

theorem munmapSpan2M (lo : 0x200000000 ≤ a.toNat) (al : a.toNat % 0x200000 = 0)
    (nz : n ≠ 0) (hi : a.toNat + n.toNat ≤ 0x200000000 + hugeBytes s) :
    Span cursor2M (UserImage.hugePages s) a (hugeUp n) (indexOf2M a)
      (indexOf2M (hugeUp n+a)) := by
  obtain ⟨_,len,bound⟩ := hugeUp_range lo al nz hi
  exact span2M lo al len bound

end Kernel.Proofs.Direct.UserAlloc
