import Kernel.Proofs.ServiceInit

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {t : Kernel.Proofs.Checked.Ena.Step cfg n}

openEnaInternals

abbrev Memory (cfg : Ena.Config) (m n : Ram) := AgreeOn cfg.writable m n

theorem Memory.bar (h : Memory cfg m n) {off len : Nat} (hi : off + len ≤ barSize) :
    readBytes m (cfg.mmioBase.toNat + off) len = readBytes n (cfg.mmioBase.toNat + off) len := by
  apply read_agree
  intro i h₁
  rw [Nat.add_assoc]
  exact h _ (.inr (bar_inside cfg (by omega)))

theorem Memory.reg (h : Memory cfg m n) {off len : Nat} (hi : off + len ≤ barSize) :
    regWord cfg m off len = regWord cfg n off len := by
  unfold regWord
  rw [h.bar hi]

theorem Memory.dma (h : Memory cfg m n) {a len : Nat} (hi : cfg.inDma a len = true) :
    readBytes m a len = readBytes n a len := by
  have bound := cfg.dmaBelowHole
  change cfg.dma.base.toNat + cfg.dma.size ≤ 0xa8000000 at bound
  simp [Ena.Config.inDma,Ena.Config.dmaBase,Ena.Config.dmaEnd] at hi
  have lo := of_decide_eq_true hi.1
  have up := of_decide_eq_true hi.2
  apply read_agree
  intro i h₁
  apply h
  left
  unfold PhysRange.contains
  rw [addr_nat (by omega)]
  omega

theorem ring_inside {base depth stride : Nat} (v : ringValid cfg base depth stride = true)
    (pos : Nat) : cfg.inDma (ringEntry base depth stride pos) stride = true := by
  simp only [ringValid,Ena.Config.inDma,Bool.and_eq_true,decide_eq_true_eq] at v
  simp [ringEntry,Ena.Config.inDma]
  have hm := Nat.mul_le_mul_right stride (Nat.mod_lt pos (show 0 < depth by omega))
  rw [Nat.succ_mul] at hm
  constructor <;> apply decide_eq_true <;> omega

theorem Memory.ring (h : Memory cfg m n) {base depth stride : Nat}
    (v : ringValid cfg base depth stride = true) (pos : Nat) :
    readBytes m (ringEntry base depth stride pos) stride =
      readBytes n (ringEntry base depth stride pos) stride :=
  h.dma (ring_inside v pos)

theorem Memory.events (h : Memory cfg m n) : barEvents cfg m = barEvents cfg n := by
  have aux (l : List Nat) (hl : ∀ x ∈ l, x ∈ triggers) :
      l.filterMap (capture cfg m) = l.filterMap (capture cfg n) := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have read : capture cfg m x = capture cfg n x := by
        unfold capture
        rw [h.bar]
        have hx := hl x (.head _)
        simp only [triggers,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [List.filterMap_cons,List.filterMap_cons,read,ih (fun _ hy => hl _ (.tail _ hy))]
  exact aux _ (fun _ hi => hi)

structure Pair (s : Kernel.Proofs.Checked.Ena.Step cfg m) (t : Kernel.Proofs.Checked.Ena.Step cfg n) : Prop where
  nic : s.nic = t.nic
  mmio : s.mmioWrites = t.mmioWrites
  tx : s.txFrames = t.txFrames
  rx : s.rxFrames = t.rxFrames
  log : s.journalRev = t.journalRev
  support : ∀ w ∈ s.journalRev, cfg.deviceWritable w.addr
  mem : Memory cfg s.ram t.ram

namespace Pair

theorem begin_pair (d : Ena.Device) (h : Memory cfg m n) :
    Pair (start cfg d m) (start cfg d n) :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun _ hw => False.elim (List.not_mem_nil hw),h⟩

theorem byte (h : Pair s t) (a : Nat) (v : UInt8) (c : DmaCause) :
    Pair (putByte s a v c) (putByte t a v c) := by
  dsimp only [putByte]
  split
  · rename_i ha
    refine ⟨h.nic,h.mmio,h.tx,h.rx,congrArg (List.cons _) h.log,?_,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with he | hw
      · subst w
        exact ha
      · exact h.support _ hw
    · intro p hp
      change peek (PhysicalMemory.write s.ram _ _) p = peek (PhysicalMemory.write t.ram _ _) p
      rw [peek_write,peek_write,show peek s.ram p = peek t.ram p from h.mem p hp]
  · exact h

theorem scalar (h : Pair s t) (a len v : Nat) (c : DmaCause) :
    Pair (putField s a len v c) (putField t a len v c) := by
  unfold putField
  exact List.foldl_rel (r := Pair) h (fun _ _ _ _ h' => h'.byte _ _ _)

theorem words (h : Pair s t) (a : Nat) (ws : List Nat) :
    Pair (putWords s a ws) (putWords t a ws) := by
  unfold putWords
  exact List.foldl_rel (r := Pair) h (fun _ _ _ _ h' => h'.scalar _ _ _ _)

theorem bytes (h : Pair s t) (a : Nat) (bs : ByteArray) (c : DmaCause) :
    Pair (putBytes s a bs c) (putBytes t a bs c) := by
  unfold putBytes
  exact List.foldl_rel (r := Pair) h (fun _ _ _ _ h' => h'.byte _ _ _)

theorem reg (h : Pair s t) (off v : Nat) :
    Pair (setReg s off v) (setReg t off v) :=
  h.scalar _ _ _ _

theorem device (h : Pair s t) (d : Ena.Device) :
    Pair {s with nic := d} {t with nic := d} :=
  ⟨rfl,h.mmio,h.tx,h.rx,h.log,h.support,h.mem⟩

theorem ctrl (h : Pair s t) (u : ControllerState) :
    Pair (withCtrl s u) (withCtrl t u) := by
  unfold withCtrl
  rw [h.nic]
  exact h.device _

theorem setQueue (h : Pair s t) (tx : Bool) (q : IoQueue) :
    Pair (withQueue s tx q) (withQueue t tx q) := by
  unfold withQueue
  rw [h.nic]
  exact h.device _

end Pair

inductive Both {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none : Both R none none
  | some {x y} : R x y → Both R (some x) (some y)

namespace Both
variable {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
  {x : Option α} {y : Option β}

theorem bind (h : Both R x y) {f : α → Option γ} {g : β → Option δ}
    (k : ∀ a b, R a b → Both S (f a) (g b)) : Both S (x >>= f) (y >>= g) := by
  cases h with
  | none => exact .none
  | some h => exact k _ _ h

theorem common (x : Option α) {f : α → Option γ} {g : α → Option δ}
    (k : ∀ a, Both S (f a) (g a)) : Both S (x >>= f) (x >>= g) := by
  cases x with
  | none => exact .none
  | some a => exact k a

theorem getD {a : α} {b : β} (h : Both R x y) (r : R a b) : R (x.getD a) (y.getD b) := by
  cases h with
  | none => exact r
  | some h => exact h

end Both

theorem Pair.consume {f : Kernel.Proofs.Checked.Ena.Step cfg m → Option (Kernel.Proofs.Checked.Ena.Step cfg m)}
    {g : Kernel.Proofs.Checked.Ena.Step cfg n → Option (Kernel.Proofs.Checked.Ena.Step cfg n)}
    (hf : ∀ s t, Pair s t → Both Pair (f s) (g t))
    (h : Pair s t) (k : Nat) : Pair (consume f s k) (consume g t k) := by
  induction k generalizing s t with
  | zero => exact h
  | succ k ih =>
    rw [consume,consume]
    generalize hx : f s = x
    generalize hy : g t = y
    have r := hf s t h
    rw [hx,hy] at r
    cases r with
    | none => exact h
    | some h' => exact ih h'

inductive Yields {α β : Type} (R : α → β → Prop) : ForInStep α → ForInStep β → Prop
  | yield {x y} : R x y → Yields R (.yield x) (.yield y)

theorem forIn_pair {α β γ : Type} {R : β → γ → Prop}
    {f : α → β → Option (ForInStep β)} {g : α → γ → Option (ForInStep γ)}
    {x : β} {y : γ} {xs : List α} (h : R x y)
    (step : ∀ a b c, R b c → Both (Yields R) (f a b) (g a c)) :
    Both R (forIn xs x f) (forIn xs y g) := by
  induction xs generalizing x y with
  | nil => exact .some h
  | cons a xs ih =>
    rw [List.forIn_cons,List.forIn_cons]
    apply (step a x y h).bind
    rintro _ _ ⟨h'⟩
    exact ih h'

def Tagged (x : Kernel.Proofs.Checked.Ena.Step cfg m × Nat) (y : Kernel.Proofs.Checked.Ena.Step cfg n × Nat) : Prop :=
  Pair x.1 y.1 ∧ x.2 = y.2

theorem Pair.tag (h : Pair s t) (x : Nat) : Tagged (s,x) (t,x) := ⟨h,rfl⟩

end Kernel.Proofs.Direct.Service
