import Harness.Proofs.VmScanOps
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

variable {j c : Nat} {mem : Ram}

def freeAt (m : Ram) (s : Fin 16) (j : Nat) :=
  (presentBit m s (vaAt j)).setWidth 32 = 0

instance (m : Ram) (s : Fin 16) (j : Nat) : Decidable (freeAt m s j) := by
  unfold freeAt; infer_instance

def freeRun (m : Ram) (s : Fin 16) (i n : Nat) :=
  ∀ t, i ≤ t → t < i+n → freeAt m s t

def noFit (m : Ram) (s : Fin 16) (n stop : Nat) :=
  ∀ v, 8192 ≤ v → v+n ≤ stop → ¬freeRun m s v n

structure FirstFit (m : Ram) (s : Fin 16) (i n : Nat) : Prop where
  lo : 8192 ≤ i
  hi : i+n ≤ 16112
  free : freeRun m s i n
  first : ∀ v, 8192 ≤ v → v < i → ¬freeRun m s v n

structure Scanning (m : Ram) (s : Fin 16) (j n c : Nat) : Prop where
  lo : 8192+c ≤ j
  hi : j < 16112
  lt : c < n
  suffix : freeRun m s (j-c) c
  cut : 8192 < j-c → ¬freeAt m s (j-c-1)
  prior : noFit m s n j

def nextCount (m : Ram) (s : Fin 16) (j c : Nat) :=
  if freeAt m s j then c+1 else 0

theorem Scanning.initial (pos : 0 < n) : Scanning mem slot 8192 n 0 := by
  exact ⟨by decide,by decide,pos,fun _ lo hi => False.elim (by omega),fun z => False.elim (by omega),
    fun _ lo hi => False.elim (by omega)⟩

theorem Scanning.found (state : Scanning mem slot j n c)
    (eq : nextCount mem slot j c = n) : FirstFit mem slot (j+1-n) n := by
  have lt := state.lt
  have lo := state.lo
  have hi := state.hi
  unfold nextCount at eq
  split at eq
  · rename_i free
    refine ⟨by omega,by omega,?_,fun v ge before => state.prior v ge (by omega)⟩
    intro t ge bound
    by_cases endPage : t = j
    · exact endPage ▸ free
    · exact state.suffix t (by omega) (by omega)
  · omega

theorem Scanning.missed (state : Scanning mem slot j n c)
    (ne : nextCount mem slot j c ≠ n) :
    noFit mem slot n (j+1) ∧ (j+1 < 16112 → Scanning mem slot (j+1) n (nextCount mem slot j c)) := by
  have lt := state.lt
  have lo := state.lo
  have prior : noFit mem slot n (j+1) := by
    intro v ge bound run
    by_cases prev : v+n ≤ j
    · exact state.prior v ge prev run
    have endFree := run j (by omega) (by omega)
    rw [nextCount,ite_eq_left endFree] at ne
    exact state.cut (by omega) (run _ (by omega) (by omega))
  refine ⟨prior,fun hi => ?_⟩
  unfold nextCount at ne ⊢
  by_cases free : freeAt mem slot j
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

theorem entryAtPage (s : Fin 16) (lt : j < 16384) :
    inWindow (vaAt j) ∧ entryOf s (vaAt j) = pteAt s j := by
  have ok : inWindow (vaAt j) := by unfold inWindow; rw [vaNat _ (by omega)]; omega
  refine ⟨ok,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [(entryBounds s ok).1,(pteNat s lt).1]
  have a : Startup.Window.page (vaAt j).toNat = j := by
    unfold Startup.Window.page Startup.Window.startVA
    rw [vaNat _ (by omega)]
    omega
  rw [a]

theorem presentSame (tr : Trail r k l (localStack sp)) (top : sp.toNat ≤ 0x1600000)
    (s : Fin 16) (lt : j < 16384) :
    presentBit (M r l) s (vaAt j) = presentBit (M r k) s (vaAt j) := by
  have := pteNat s lt
  have eq := sameHighWord tr lt s (by unfold area localStack; omega)
  unfold presentBit
  rw [(entryAtPage s lt).2,Transfer.low32,Transfer.low32]
  unfold D at eq
  rw [eq]

end VmClock
end JobChannel.HTTPS.Agent.Low
