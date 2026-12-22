import Harness.Proofs.HugeRange
import Harness.Proofs.HugeOffsets
import Harness.Proofs.VmHugeRange

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

open Kernel.Spec.PageTable

variable {j c : Nat} {mem : Ram}

def hugeFreeAt (m : Ram) (s : Fin 16) (j : Nat) :=
  (hugeBit m s (hugeVaAt j)).setWidth 32 = 0

instance (m : Ram) (s : Fin 16) (j : Nat) : Decidable (hugeFreeAt m s j) := by
  unfold hugeFreeAt; infer_instance

def hugeFreeRun (m : Ram) (s : Fin 16) (i n : Nat) :=
  ∀ t, i ≤ t → t < i+n → hugeFreeAt m s t

def hugeNoFit (m : Ram) (s : Fin 16) (n stop : Nat) :=
  ∀ v, v+n ≤ stop → ¬hugeFreeRun m s v n

structure HugeFirstFit (m : Ram) (s : Fin 16) (i n : Nat) : Prop where
  hi : i+n ≤ Hybrid.hugePages s
  free : hugeFreeRun m s i n
  first : ∀ v, v < i → ¬hugeFreeRun m s v n

structure HugeScanning (m : Ram) (s : Fin 16) (j n c : Nat) : Prop where
  lo : c ≤ j
  hi : j < Hybrid.hugePages s
  lt : c < n
  suffix : hugeFreeRun m s (j-c) c
  cut : 0 < j-c → ¬hugeFreeAt m s (j-c-1)
  prior : hugeNoFit m s n j

def hugeNextCount (m : Ram) (s : Fin 16) (j c : Nat) :=
  if hugeFreeAt m s j then c+1 else 0

theorem HugeScanning.initial (pos : 0 < n) : HugeScanning mem slot 0 n 0 := by
  have posSlots := (hugeBound slot).1
  rw [←(Hybrid.user_huge_bytes slot).1] at posSlots
  unfold hugePageSize at posSlots
  exact ⟨by decide,by omega,pos,fun _ lo hi => False.elim (by omega),fun z => False.elim (by omega),
    fun _ hi => False.elim (by omega)⟩

theorem HugeScanning.found (state : HugeScanning mem slot j n c)
    (eq : hugeNextCount mem slot j c = n) : HugeFirstFit mem slot (j+1-n) n := by
  have lt := state.lt
  have lo := state.lo
  have hi := state.hi
  unfold hugeNextCount at eq
  split at eq
  · rename_i free
    refine ⟨by omega,?_,fun v before => state.prior v (by omega)⟩
    intro t ge bound
    by_cases endPage : t = j
    · exact endPage ▸ free
    · exact state.suffix t (by omega) (by omega)
  · omega

theorem HugeScanning.missed (state : HugeScanning mem slot j n c)
    (ne : hugeNextCount mem slot j c ≠ n) :
    hugeNoFit mem slot n (j+1) ∧ (j+1 < Hybrid.hugePages slot → HugeScanning mem slot (j+1) n (hugeNextCount mem slot j c)) := by
  have lt := state.lt
  have lo := state.lo
  have prior : hugeNoFit mem slot n (j+1) := by
    intro v bound run
    by_cases prev : v+n ≤ j
    · exact state.prior v prev run
    have endFree := run j (by omega) (by omega)
    rw [hugeNextCount,ite_eq_left endFree] at ne
    exact state.cut (by omega) (run _ (by omega) (by omega))
  refine ⟨prior,fun hi => ?_⟩
  unfold hugeNextCount at ne ⊢
  by_cases free : hugeFreeAt mem slot j
  · rw [ite_eq_left free] at ne ⊢
    refine ⟨by omega,hi,by omega,?_,?_,prior⟩
    · intro t ge bound
      by_cases endPage : t = j
      · exact endPage ▸ free
      · exact state.suffix t (by omega) (by omega)
    · rw [show j+1-(c+1) = j-c by omega]; exact state.cut
  · rw [ite_eq_right free]
    exact ⟨by omega,hi,by omega,fun _ ge bound => False.elim (by omega),
      fun _ => by rw [show j+1-0-1 = j by omega]; exact free,prior⟩

theorem hugeBitSame (tr : Trail r k l (localStack sp)) (top : sp.toNat ≤ 0x1600000)
    (s : Fin 16) (lt : j < Hybrid.hugePages s) :
    hugeBit (M r l) s (hugeVaAt j) = hugeBit (M r k) s (hugeVaAt j) := by
  have bd := Nat.lt_of_lt_of_le lt (Hybrid.hugePages_le s)
  have := hugePdeBounds s bd
  have eq := sameHugeWord tr bd s (by unfold area localStack; omega)
  unfold hugeBit
  rw [hugeVaIndex (Nat.le_of_lt bd),Transfer.low32,Transfer.low32]
  unfold D at eq
  rw [eq]

end VmClock
end JobChannel.HTTPS.Agent.Low
