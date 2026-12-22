import Kernel.Proofs.ServiceTailRegisters

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

namespace Shadow
variable {cfg : Ena.Config} {m : Ram} {s t u : Kernel.Proofs.Checked.Ena.Step cfg m}

structure Stage (s t : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  bar : Frame cfg.bar0Range.contains s.ram t.ram
  reset : t.nic.resetting = s.nic.resetting
  head : t.nic.adminHead = s.nic.adminHead

structure Stable (s t : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  bar : Frame cfg.bar0Range.contains s.ram t.ram
  reset : t.nic.resetting = s.nic.resetting

structure Progress (s t : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  bar : Frame (Rest cfg) s.ram t.ram
  reset : t.nic.resetting = s.nic.resetting
  tail : Safe cfg s.nic s.ram → Safe cfg t.nic t.ram

theorem Stage.refl (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Stage s s := ⟨.refl _,rfl,rfl⟩

theorem Stage.trans (h : Stage s t) (r : Stage t u) : Stage s u :=
  ⟨h.bar.trans r.bar,r.reset.trans h.reset,r.head.trans h.head⟩

theorem Stage.stable (h : Stage s t) : Stable s t := ⟨h.bar,h.reset⟩

theorem Stable.refl (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Stable s s := (Stage.refl s).stable

theorem Stable.trans (h : Stable s t) (r : Stable t u) : Stable s u :=
  ⟨h.bar.trans r.bar,r.reset.trans h.reset⟩

theorem Stable.branch {p : Prop} [Decidable p] (h : Stable s t) (r : Stable s u) :
    Stable s (if p then t else u) := by split <;> assumption

theorem Stable.progress (h : Stable s t) : Progress s t := by
  refine ⟨h.bar.mono (fun _ hp => hp.1),h.reset,?_⟩
  have eq := same_of_full (off := Reg.acqTail) h.bar (by decide)
  intro ok r
  rw [eq.reg] at r
  exact (ok r).frame eq

theorem Stage.progress (h : Stage s t) : Progress s t := h.stable.progress

theorem Progress.refl (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Progress s s := (Stage.refl s).progress

theorem Progress.trans (h : Progress s t) (r : Progress t u) : Progress s u :=
  ⟨h.bar.trans r.bar,r.reset.trans h.reset,fun c => r.tail (h.tail c)⟩

theorem Stage.tail (h : Stage s t) (head v : Nat) :
    Progress s (setReg { t with nic := { t.nic with adminHead := head } } Reg.acqTail v) := by
  apply h.progress.trans
  have ht : Reg.acqTail + 4 ≤ barSize := by decide
  let a := { t with nic := { t.nic with adminHead := head } }
  have hr := congrArg Ena.Device.resetting (write a ht v).1
  exact ⟨tail_write a v,hr,
    fun _ => (written a ht v).coherent.safe⟩

theorem dma_below {a len : Nat} (h : cfg.inDma a len = true) :
    a + len ≤ enaBarLo := by
  simp only [Ena.Config.inDma,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Nat.le_trans h.2 cfg.dmaBelowHole

theorem Stage.byte (h : Stage s t) {a : Nat} (v : UInt8) (c : DmaCause)
    (ha : a < enaBarLo) : Stage s (putByte t a v c) := by
  apply h.trans
  dsimp only [putByte]
  split
  · refine ⟨Frame.write _ _ _ ?_,rfl,rfl⟩
    intro hp
    have hb : enaBarLo ≤ (BitVec.ofNat 64 a).toNat :=
      Nat.le_trans cfg.inPciHole.1 hp.1
    have hu : enaBarLo < 2^64 := by decide
    rw [addr_nat (by omega)] at hb
    omega
  · exact .refl _

private theorem Stage.store (h : Stage s t) {a len : Nat} (f : Nat → UInt8)
    (c : DmaCause) (ha : a + len ≤ enaBarLo) :
    Stage s ((List.range len).foldl (fun y i => putByte y (a+i) (f i) c) t) := by
  induction len with
  | zero => exact h
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact (ih (by omega)).byte _ _ (by omega)

theorem Stage.scalar (h : Stage s t) {a len : Nat} (v : Nat) (c : DmaCause)
    (ha : a + len ≤ enaBarLo) : Stage s (putField t a len v c) :=
  h.store (octets v) c ha

theorem Stage.bytes (h : Stage s t) {a : Nat} (f : ByteArray) (c : DmaCause)
    (ha : a + f.size ≤ enaBarLo) : Stage s (putBytes t a f c) :=
  h.store (fun i => f[i]!) c ha

theorem Stage.ctrl (h : Stage s t) (v : ControllerState) : Stage s (withCtrl t v) :=
  ⟨h.bar,h.reset,h.head⟩

theorem Stage.queue (h : Stage s t) (tx : Bool) (q : IoQueue) : Stage s (withQueue t tx q) := by
  cases tx <;> exact ⟨h.bar,h.reset,h.head⟩

theorem Stage.branch {p : Prop} [Decidable p] (h : Stage s t) (r : Stage s u) :
    Stage s (if p then t else u) := by split <;> assumption

inductive Upon {α : Type} (P : α → Prop) : Option α → Prop where
  | none : Upon P none
  | some {x : α} : P x → Upon P (some x)

namespace Upon
variable {α β : Type} {P : α → Prop} {Q : β → Prop} {x : Option α}

theorem bind (h : Upon P x) {f : α → Option β}
    (k : ∀ a, P a → Upon Q (f a)) : Upon Q (x >>= f) := by
  cases h with
  | none => exact .none
  | some h => exact k _ h

theorem input (x : Option α) {f : α → Option β}
    (k : ∀ a, x = Option.some a → Upon Q (f a)) : Upon Q (x >>= f) := by
  cases x with
  | none => exact .none
  | some a => exact k a rfl

theorem checked {p : Prop} [Decidable p] {f : Unit → Option β}
    (k : p → Upon Q (f ())) : Upon Q ((guard p : Option Unit) >>= f) := by
  by_cases hp : p
  · simpa [guard,hp] using k hp
  · simp [guard,hp]
    exact .none

theorem mono {R : α → Prop} (h : Upon P x) (k : ∀ a, P a → R a) : Upon R x := by
  cases h with
  | none => exact .none
  | some h => exact .some (k _ h)

theorem getD {a : α} (h : Upon P x) (r : P a) : P (x.getD a) := by
  cases h with
  | none => exact r
  | some h => exact h

theorem out {a : α} (h : Upon P x) (r : x = Option.some a) : P a := by
  rw [r] at h
  cases h with
  | some h => exact h

theorem loop {f : α → Option α} (step : ∀ a, P a → Upon P (f a)) {a : α} (h : P a)
    (n : Nat) : P (consume f a n) := by
  induction n generalizing a with
  | zero => exact h
  | succ n ih =>
    rw [consume]
    cases hf : f a with
    | none => exact h
    | some b => exact ih ((step a h).out hf)

inductive Yield (P : α → Prop) : ForInStep α → Prop where
  | yield {x : α} : P x → Yield P (.yield x)

theorem each {f : β → α → Option (ForInStep α)} {a : α} {xs : List β}
    (h : P a) (step : ∀ b a, P a → Upon (Yield P) (f b a)) :
    Upon P (forIn xs a f) := by
  induction xs generalizing a with
  | nil => exact .some h
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply (step x a h).bind
    rintro _ ⟨hy⟩
    exact ih hy

end Upon

end Shadow

end Kernel.Proofs.Direct.Service
