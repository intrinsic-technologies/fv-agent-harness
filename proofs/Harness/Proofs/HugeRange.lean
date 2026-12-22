import Harness.Proofs.HugeData
import Harness.Proofs.VmRemove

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

theorem hugeLeafAddress (s : Fin 16) {i : Nat} (hi : i < 16384) :
    leafWrite s (hugePde s i) 8 ∧ ∀ j < 8, remoteByte (hugePde s i + num j) := by
  apply leafAddress s (j := 16384+i) (by omega)
  apply BitVec.eq_of_toNat_eq
  have low : (Transfer.ptBase s).toNat = (c6iMetalLayout.slotPml4 s).toNat + 0x3000 :=
    Hybrid.addrNat s 0x3000 (by decide)
  have b := hugePdeBounds s hi
  rw [BitVec.toNat_add,Transfer.wordNat (by omega),low,Nat.mod_eq_of_lt (by omega)]
  omega

theorem moveHugePde {A : Nat → Prop} (tr : Trail r k l A) (lt : i < 16384)
    (rd : Backed (M r k) (hugePde slot i) 8) (miss : ∀ y, area (hugePde slot i) 8 y → ¬ A y) :
    Backed (M r l) (hugePde slot i) 8 ∧
      (hugeAbsent (M r l) slot i ↔ hugeAbsent (M r k) slot i) := by
  have far := (hugeLeafAddress slot lt).2
  have eq (j : Nat) (hj : j < 8) :
      (M r l)[hugePde slot i + num j]? = (M r k)[hugePde slot i + num j]? := by
    apply tr.byte _ (.inr (far j hj))
    apply miss
    unfold area
    rw [show (hugePde slot i + num j).toNat = _ from rd.addr hj]
    omega
  refine ⟨⟨rd.lo,rd.hi,?_⟩,?_⟩
  · intro j hj
    exact (eq j hj).symm ▸ rd.live j hj
  · have same : D r l (hugePde slot i) 8 = D r k (hugePde slot i) 8 :=
      loadEq _ _ (fun j hj => eq j (by omega))
    unfold hugeAbsent
    unfold D at same
    rw [same]

theorem sameHugeWord {A : Nat → Prop} (tr : Trail r k l A)
    (lt : i < 16384) (s : Fin 16) (off : ∀ y, area (hugePde s i) 8 y → ¬ A y) :
    D r l (hugePde s i) 64 = D r k (hugePde s i) 64 := by
  apply loadEq
  intro j hj
  have far := (hugeLeafAddress s lt).2
  apply tr.byte _ (.inr (far j hj))
  apply off
  have := hugePdeBounds s lt
  unfold area
  rw [BitVec.toNat_add,Transfer.wordNat (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

def hugeTouched (s : Fin 16) (i n y : Nat) :=
  area (field s 760) 8 y ∨ ∃ j, i ≤ j ∧ j < i+n ∧ area (hugePde s j) 8 y

def hugeBackedRange (s : Fin 16) (i n : Nat) (mem : Ram) :=
  ∀ j, i ≤ j → j < i+n → Backed mem (hugePde s j) 8

def hugeDropCount (mem : Ram) (s : Fin 16) (i : Nat) : Nat → Word → Word
  | 0, c => c
  | n+1, c => hugeDropCount mem s (i+1) n (if hugeAbsent mem s i then c else c - 512)

theorem sameHugeCount {m m' : Ram}
    (eq : ∀ j, i ≤ j → j < i+n → (hugeAbsent m slot j ↔ hugeAbsent m' slot j)) :
    hugeDropCount m slot i n w = hugeDropCount m' slot i n w := by
  induction n generalizing i w with
  | zero => rfl
  | succ n ih =>
    have start := eq i (by omega) (by omega)
    rw [hugeDropCount,hugeDropCount]
    by_cases ok : hugeAbsent m slot i
    · rw [ite_eq_left ok,ite_eq_left (start.mp ok)]
      exact ih (fun j lo hi => eq j (by omega) (by omega))
    · rw [ite_eq_right ok,ite_eq_right (fun h => ok (start.mpr h))]
      exact ih (fun j lo hi => eq j (by omega) (by omega))

theorem hugePdeApart {j : Nat} (s : Fin 16) (hi : i < 16384) (hj : j < 16384) (ne : i ≠ j) :
    ∀ y, area (hugePde s j) 8 y → ¬ pairMask s (hugePde s i) y := by
  have b := hugePdeBounds s hi
  have c := hugePdeBounds s hj
  have d := fieldNat s (j := 760) (by decide)
  unfold area pairMask area
  omega

theorem hugeTouchedBounds (s : Fin 16) (ok : i+n ≤ Hybrid.hugePages s) {y : Nat} (hit : hugeTouched s i n y) :
    area (field s 760) 8 y ∨ 0x1a00000 ≤ y ∧ y < 0x21a00000 ∧ area (Transfer.ptBase s) (32768*8) y := by
  have cap := Hybrid.hugePages_le s
  have low : (Transfer.ptBase s).toNat = (c6iMetalLayout.slotPml4 s).toNat + 0x3000 :=
    Hybrid.addrNat s 0x3000 (by decide)
  rcases hit with h|⟨j,lo,hi,h⟩
  · exact .inl h
  have := hugePdeBounds s (i := j) (by omega)
  unfold area at *
  right
  omega

structure HugeUnmapData (r : KernelRun) (k : Nat) (s : Fin 16) (i n : Nat) : Prop where
  bd : i+n ≤ Hybrid.hugePages s
  root : D r k (field s 728) 64 = c6iMetalLayout.slotPml4 s
  row : HugeData s (M r k)
  paths : kernelPaths s (M r k)
  rd : hugeBackedRange s i n (M r k)

structure HugeUnmapResult (r : KernelRun) (k l : Nat) (s : Fin 16) (i n : Nat) : Prop where
  pages : mappedCount r l s = hugeDropCount (M r k) s i n (mappedCount r k s)
  entries : ∀ j, i ≤ j → j < i+n → D r l (hugePde s j) 64 =
    if hugeAbsent (M r k) s j then D r k (hugePde s j) 64 else 0
  paths : kernelPaths s (M r l)
  rd : hugeBackedRange s i n (M r l)

def hugeUnmapMask (s : Fin 16) (i n : Nat) (sp : Word) (y : Nat) :=
  localStack sp y ∨ hugeTouched s i n y

theorem hugeStackRange (tr : Trail r k l (localStack sp)) (room : sp.toNat ≤ 0x1600000)
    (data : HugeUnmapData r k slot i n) : HugeUnmapData r l slot i n := by
  have bound : ∀ y, localStack sp y → y < 0x1600000 := by unfold localStack; omega
  refine ⟨data.bd,(stackField tr slot (by decide)).trans data.root,?_,
    kernelPathsOfTrail data.paths tr bound,?_⟩
  · exact data.row.preserve (fun x hx => tr.byte x (.inl (by omega)) (by unfold localStack; omega))
  · intro j lo hi
    have bd := Nat.le_trans data.bd (Hybrid.hugePages_le slot)
    have pte := hugePdeBounds slot (i := j) (by omega)
    exact (moveHugePde tr (by omega) (data.rd j lo hi) (by unfold area localStack; omega)).1

theorem HugeUnmapResult.before {m : Nat} (res : HugeUnmapResult r l m slot i n)
    (tr : Trail r k l (localStack sp)) (room : sp.toNat ≤ 0x1600000)
    (data : HugeUnmapData r k slot i n) : HugeUnmapResult r k m slot i n := by
  have bd := Nat.le_trans data.bd (Hybrid.hugePages_le slot)
  have same (j : Nat) (lo : i ≤ j) (hi : j < i+n) :
      hugeAbsent (M r l) slot j ↔ hugeAbsent (M r k) slot j := by
    have := hugePdeBounds slot (i := j) (by omega)
    exact (moveHugePde tr (by omega) (data.rd j lo hi) (by unfold area localStack; omega)).2
  refine ⟨?_,?_,res.paths,res.rd⟩
  · have count : mappedCount r l slot = mappedCount r k slot := stackField tr slot (by decide)
    rw [res.pages,sameHugeCount same,count]
  · intro j lo hi
    have := hugePdeBounds slot (i := j) (by omega)
    rw [res.entries j lo hi,sameHugeWord tr (i := j) (by omega) slot (by unfold area localStack; omega)]
    by_cases miss : hugeAbsent (M r l) slot j
    · rw [ite_eq_left miss,ite_eq_left ((same j lo hi).mp miss)]
    · rw [ite_eq_right miss,ite_eq_right (fun z => miss ((same j lo hi).mpr z))]

theorem HugeUnmapResult.after {m : Nat} (res : HugeUnmapResult r k l slot i n)
    (tr : Trail r l m noWrite) (bd : i+n ≤ Hybrid.hugePages slot) : HugeUnmapResult r k m slot i n := by
  have bound := Nat.le_trans bd (Hybrid.hugePages_le slot)
  refine ⟨(countRead tr slot).trans res.pages,?_,kernelPathsOfTrail res.paths tr (fun _ z => False.elim z),
    fun j lo hi => (moveHugePde tr (by omega) (res.rd j lo hi) (fun _ _ z => z)).1⟩
  intro j lo hi
  exact (sameHugeWord tr (i := j) (by omega) slot (fun _ _ z => z)).trans (res.entries j lo hi)

end VmClock
end JobChannel.HTTPS.Agent.Low
