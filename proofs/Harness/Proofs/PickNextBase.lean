import Harness.Proofs.SchedOps
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}
open Pipes Loop
variable {l u : Nat} {sp ret w : Word} {d : BitVec 5} {slot : Fin 16}

namespace Sched
variable {cur old : Option Slot} {j stop : Nat} {nxt : Slot} {rv : Word}

abbrev block : Word := 0x4000000000000000
def beginAt (cur : Option Slot) : Word := (key cur + 1).setWidth 64
def candidate (cur : Option Slot) (j : Nat) : Slot :=
  ⟨(cur.elim 0 (fun s => s.val + 1) + j) % 16, Nat.mod_lt _ (by decide)⟩
def prevRootAddr (cur : Option Slot) : Word := cur.elim 0x20d010 (fun s => field s 728)
def serviceSwitch (_r : KernelRun) (_k : Nat) (cur : Option Slot) (s : Slot) : Bool :=
  !decide (key cur = 0) && decide (idx s = 0)

theorem serviceSwitch_iff : serviceSwitch r k cur slot = true ↔
    slot = 0 ∧ cur ≠ some 0 := by
  have a : idx slot = 0 ↔ slot = 0 := by revert slot; decide +kernel
  have b : key cur = 0 ↔ cur = some 0 := keyEq cur 0
  simp only [serviceSwitch,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    decide_eq_false_iff_not,a,b]
  exact and_comm

def transferByte (s : Slot) (y : Nat) :=
  (0x212960 ≤ y ∧ y < 0x222ae0) ∨
  (0x629980 ≤ y ∧ y < 0x62a980) ∨
  ((c6iMetalLayout.slotBase s).toNat ≤ y ∧ y < (c6iMetalLayout.slotBase s).toNat + c6iMetalLayout.slotSize s)

theorem transferHigh (hit : transferByte slot j) : 0x212960 ≤ j ∧ (j < 0x62a980 ∨ 2^32 ≤ j) := by
  have bd : 2^32 ≤ (c6iMetalLayout.slotBase slot).toNat :=
    (by decide +kernel : ∀ s, 2^32 ≤ (c6iMetalLayout.slotBase s).toNat) slot
  unfold transferByte at hit
  omega

def syscallWrites (sp : Word) (s : Slot) (rv : Word) (y : Nat) :=
  localStack sp y ∨ (rv ≠ block ∧ transferByte s y)

structure Retried (r : KernelRun) (k l : Nat) (root sp : Word) (s : Slot) (rv : Word) : Prop
    extends Walk r k l root 0x20858a (syscallWrites sp s rv) where
  ptr : R r l 4 = sp + 8
  result : R r l 0 = rv
  saved : ∀ j, callee j → j ≠ 4 → R r l j = R r k j

def retryRoot (cur : Option Slot) (sw : Bool) := if sw then rootOf (some 0) else rootOf cur

def stackByte (y : Nat) := 0x1200000 ≤ y ∧ y < 0x1600000

theorem stackBound (hi : sp.toNat + 8 ≤ 0x1600000) (j : Nat) (hit : localStack sp j) :
    stackByte j := ⟨hit.1,by have := hit.2; omega⟩

def privateData (y : Nat) :=
  (0x1200000 ≤ y ∧ y < 0x1600000) ∨ (0x20d1f0 ≤ y ∧ y < 0x20d200) ∨
  ∃ s : Slot, area (proc s) 744 y

theorem privateBounds (h : privateData j) :
    (0x1200000 ≤ j ∧ j < 0x1600000) ∨ (0x20d1f0 ≤ j ∧ j < 0x210b10) := by
  rcases h with h|h|⟨s,h⟩
  · exact .inl h
  · omega
  · unfold area at h; rw [procNat] at h; omega

def AfterRetry (r : KernelRun) (k l : Nat) (Post : Nat → Nat → Prop) : Prop :=
  ∃ u1 u2, k ≤ u1 ∧ u1 ≤ u2 ∧ u2 ≤ l ∧
    Trail r k u1 stackByte ∧ Post u1 u2 ∧ Trail r u2 l privateData

theorem AfterRetry.before {k0 : Nat} {Post : Nat → Nat → Prop}
    (t : Trail r k0 k stackByte) (h : AfterRetry r k l Post) :
    AfterRetry r k0 l Post := by
  obtain ⟨u1, u2, h1, h2, h3, t1, hp, t2⟩ := h
  exact ⟨u1, u2, Nat.le_trans t.order h1, h2, h3, t.trans t1, hp, t2⟩

theorem AfterRetry.after {l1 : Nat} {Post : Nat → Nat → Prop}
    (h : AfterRetry r k l Post) (t : Trail r l l1 privateData) :
    AfterRetry r k l1 Post := by
  obtain ⟨u1, u2, h1, h2, h3, t1, hp, t2⟩ := h
  exact ⟨u1, u2, h1, h2, Nat.le_trans h3 t.order, t1, hp, t2.trans t⟩

def Callback (r : KernelRun) (entry : Nat) (root : Word) (s : Slot) (rv : Word)
    (Post : Nat → Nat → Prop := fun _ _ => True) :=
  ∀ ⦃k sp⦄, Trail r entry k stackByte → Here r k root 0x208280 →
    R r k 7 = proc s → R r k 4 = sp → Room sp 152 →
    Contains (M r k) sp 0x20858a → D r k (field s 688) 32 = 2 →
    ∃ l, Retried r k l root sp s rv ∧ Post k l

def RetryAt (r : KernelRun) (k : Nat) (cur : Option Slot) (s : Slot) (rv : Word)
    (Post : Nat → Nat → Prop := fun _ _ => True) :=
  Callback r k (retryRoot cur (serviceSwitch r k cur s)) s rv Post

theorem Callback.move {Post : Nat → Nat → Prop} (cb : Callback r k root slot rv Post)
    (tr : Trail r k l stackByte) : Callback r l root slot rv Post :=
  by intro u sp path; exact cb (sp := sp) (tr.trans path)

theorem RetryAt.move {Post : Nat → Nat → Prop} (cb : RetryAt r k cur slot rv Post)
    (tr : Trail r k l stackByte) : RetryAt r l cur slot rv Post := by
  have eq : serviceSwitch r l cur slot = serviceSwitch r k cur slot := rfl
  unfold RetryAt
  rw [eq]
  exact Callback.move cb tr

structure Roots (r : KernelRun) (k : Nat) (cur : Option Slot) : Prop where
  current : D r k 0x20d1f0 32 = key cur
  prev : D r k (prevRootAddr cur) 64 = rootOf cur
  service : D r k (field 0 728) 64 = rootOf (some 0)

def scratch (sp : Word) := localStack (down sp 48)
def work (sp : Word) (s : Slot) (rv : Word) (y : Nat) :=
  scratch sp y ∨ (rv ≠ block ∧ transferByte s y)

def commitBytes (s : Slot) (y : Nat) := area (field s 624) 8 y ∨ area (field s 688) 4 y
def pickWrites (sp : Word) (s : Slot) (ans : Option Word) (y : Nat) :=
  localStack sp y ∨ (ans.isSome ∧ (commitBytes s y ∨ transferByte s y))

def scanned (sp : Word) (s : Slot) (ans : Option Word) (y : Nat) :=
  scratch sp y ∨ (ans.isSome ∧ (commitBytes s y ∨ transferByte s y))

theorem workSafe (hit : work sp slot rv j) : 0x212960 ≤ j := by
  rcases hit with ⟨h,_⟩|⟨_,h⟩
  · omega
  exact (transferHigh h).1

theorem prevLoc (cur : Option Slot) : loc (prevRootAddr cur) 8 := by
  cases cur with
  | none => left; decide +kernel
  | some s => exact fieldLoc _ (by decide)

theorem prevRange (cur : Option Slot) : (prevRootAddr cur).toNat + 8 ≤ 0x210b10 := by
  cases cur with
  | none => decide +kernel
  | some s => change (field s 728).toNat + 8 ≤ _; rw [fieldNat _ (by decide)]; omega

theorem Roots.move {A : Nat → Prop} (h : Roots r k cur) (t : Trail r k l A)
    (safe : ∀ y, A y → 0x212960 ≤ y) : Roots r l cur := by
  have rd (a : Word) (n : Nat) (bd : a.toNat + n/8 ≤ 0x210b10) :
      D r l a n = D r k a n := t.read _ _ (by omega)
        (by intro y hit bad; have := safe y bad; unfold area at hit; omega)
  exact ⟨(rd _ _ (by decide)).trans h.current,
    (rd _ _ (prevRange cur)).trans h.prev,(rd _ _ (by decide +kernel)).trans h.service⟩

theorem workRead (t : Trail r k l (work sp slot rv)) (a : Word) (n : Nat)
    (bd : a.toNat + n/8 ≤ 0x210b10) : D r l a n = D r k a n :=
  t.read _ _ (by omega) (by intro y hit bad; have := workSafe bad; unfold area at hit; omega)

theorem scratchRead (t : Trail r k l (scratch sp)) (a : Word) (n : Nat)
    (bd : a.toNat + n/8 ≤ 0x1200000) : D r l a n = D r k a n :=
  t.read _ _ (by omega) (by unfold area scratch localStack; intros; omega)

theorem choiceBits (c : Option Slot) (j : Nat) (hj : j < 16) :
    (((zext (beginAt c + (num j <<< 0) + 0)).setWidth 32 &&& 15).setWidth 64) =
      idx (candidate c j) := by
  have all : ∀ s : Option Slot, ∀ t : Slot,
      (((zext (beginAt s + (num t.val <<< 0) + 0)).setWidth 32 &&& 15).setWidth 64) =
        idx (candidate s t.val) := by
    intro s; cases s with
    | none => decide +kernel
    | some i => revert i; decide +kernel
  exact all c ⟨j,hj⟩

theorem fromCurrent (cur : Option Slot) :
    (((key cur).setWidth 64).setWidth 32 + 1).setWidth 64 = beginAt cur := by
  cases cur with
  | none => decide +kernel
  | some i => revert i; decide +kernel

theorem nextCounter (hj : j + 1 < 16) :
    ((num j).setWidth 32 + 1).setWidth 64 = num (j+1) ∧
    (num (j+1)).setWidth 32 ≠ 16 := by
  have all : ∀ i : Fin 15, ((num i.val).setWidth 32 + 1).setWidth 64 = num (i.val+1) ∧
    (num (i.val+1)).setWidth 32 ≠ 16 := by decide +kernel
  exact all ⟨j,by omega⟩

theorem selectRoot (cur : Option Slot) :
    (if decide ((key cur).setWidth 64 = 0xffffffff) then (0x20d010 : Word)
     else scaled ((key cur).setWidth 64) + 0x20d4e8) = prevRootAddr cur := by
  cases cur with
  | none => decide +kernel
  | some i => revert i; decide +kernel

theorem lowByte (b : BitVec 8) (w : Word) : (mergeGPR 8 b w).setWidth 8 = b := by
  exact setWidth_mergeGPR8 b w

theorem flagAnd (x y : Bool) : flagByte x &&& flagByte y = flagByte (x && y) := by
  cases x <;> cases y <;> rfl

theorem isOne (x : Bool) : decide (flagByte x = 1) = x := by cases x <;> rfl

theorem fieldBound (s : Slot) {off n : Nat} (bd : off+n/8 ≤ 912) :
    (field s off).toNat + n/8 ≤ 0x210b10 := by rw [fieldNat _ (by omega)]; omega

theorem downSub (sp : Word) (i n : Nat) :
    down sp i - BitVec.ofNat 64 n = down sp (i+n) := by
  unfold down
  rw [BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,
    BitVec.add_assoc,BitVec.neg_add,BitVec.sub_eq_add_neg]

theorem local1 (sp : Word) : down sp 8 + 0xffffffffffffffd0 = down sp 56 := by
  unfold down; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; congr 1
theorem local2 (sp : Word) : down sp 8 + 0xffffffffffffffc8 = down sp 64 := by
  unfold down; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; congr 1

structure Cursor (r : KernelRun) (k : Nat) (cur : Option Slot) (sp : Word) (j : Nat) : Prop where
  rsp : R r k 4 = down sp 72
  rbp : R r k 5 = down sp 8
  start : R r k 6 = beginAt cur
  count : R r k 12 = num j
  localStart : D r k (down sp 56) 64 = beginAt cur

structure Selected (r : KernelRun) (k : Nat) (cur : Option Slot) (sp : Word) (j : Nat)
    (s : Slot) : Prop extends Cursor r k cur sp j where
  index : R r k 13 = idx s
  offset : R r k 14 = disp s
  state : R r k 2 = field s 688

structure Parked (r : KernelRun) (k : Nat) (sp : Word) (j : Nat) (s : Slot) : Prop where
  rsp : R r k 4 = down sp 72
  rbp : R r k 5 = down sp 8
  count : R r k 12 = num j
  index : R r k 13 = idx s
  offset : R r k 14 = disp s

end Sched
end JobChannel.HTTPS.Agent.Low
