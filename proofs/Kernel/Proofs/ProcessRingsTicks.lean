import Kernel.Proofs.ProcessRings

set_option autoImplicit false
namespace Kernel.Proofs.Direct.ProcessRings
open X86.Machine Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView

variable {s : TraceStates} {k n t : Nat} {p q : Rings.Pipe}

def HeadSite (s : TraceStates) (t : Nat) (p : Rings.Pipe) : Prop :=
  (s t).cpu.CPL = 0 ∧ (s t).cpu.RIP = 0x20265b ∧ (s t).cpu.GPR[12].toNat = (Rings.base p + 16).toNat ∧
    (s (t+1)).cpu.RIP = 0x202660

def Cells (s : TraceStates) (t : Nat) (p : Rings.Pipe) : Prop :=
  ∀ i < Rings.capacity, Rings.cell s (t+1) p i = Rings.cell s t p i

structure Quiet (s : TraceStates) (t : Nat) (p : Rings.Pipe) : Prop where
  cnt : Rings.count s (t+1) p = Rings.count s t p
  hd : head s (t+1) p = head s t p
  cells : Cells s t p

structure Put (s : TraceStates) (t : Nat) (p : Rings.Pipe) : Prop where
  cnt : Rings.count s (t+1) p = Rings.count s t p
  hd : head s (t+1) p = head s t p
  cells : ∃ i, Rings.count s t p + i < Rings.capacity ∧ ∀ c < Rings.capacity,
    c ≠ ((head s t p + Rings.count s t p) % Rings.capacity + i) % Rings.capacity →
      Rings.cell s (t+1) p c = Rings.cell s t p c

structure Raise (s : TraceStates) (t : Nat) (p : Rings.Pipe) : Prop where
  hd : head s (t+1) p = head s t p
  cells : Cells s t p
  grow : Rings.count s t p ≤ Rings.count s (t+1) p
  bound : Rings.count s (t+1) p ≤ Rings.capacity

structure Advance (s : TraceStates) (t : Nat) (p : Rings.Pipe) (e : Nat) : Prop where
  cnt : Rings.count s (t+1) p = Rings.count s t p
  hd : head s (t+1) p = (head s t p + e) % Rings.capacity
  cells : Cells s t p
  pos : 0 < e
  le : e ≤ Rings.count s t p
  cap : e ≤ Rings.capacity

structure Lower (s : TraceStates) (t : Nat) (p : Rings.Pipe) (e : Nat) : Prop where
  hd : head s (t+1) p = head s t p
  cells : Cells s t p
  cnt : Rings.count s (t+1) p = Rings.count s t p - e

def Open (s : TraceStates) (k : Nat) (p : Rings.Pipe) (j n e : Nat) : Prop :=
  j < n ∧ HeadSite s (k+j) p ∧ Advance s (k+j) p e ∧
    ∀ u, j < u → u < n → Quiet s (k+u) p

def Closed (s : TraceStates) (k : Nat) (p : Rings.Pipe) (n : Nat) : Prop :=
  ∀ j e, ¬ Open s k p j n e

inductive Tick (s : TraceStates) (k n : Nat) (p : Rings.Pipe) : Prop
  | quiet : ¬ HeadSite s (k+n) p → Quiet s (k+n) p → Tick s k n p
  | put : ¬ HeadSite s (k+n) p → Closed s k p n → Put s (k+n) p → Tick s k n p
  | raise : ¬ HeadSite s (k+n) p → Closed s k p n → Raise s (k+n) p → Tick s k n p
  | advance {e : Nat} : HeadSite s (k+n) p → Closed s k p n → Advance s (k+n) p e →
      Tick s k n p
  | lower {j e : Nat} : ¬ HeadSite s (k+n) p → Open s k p j n e → Lower s (k+n) p e →
      Tick s k n p

structure Ticks (s : TraceStates) (k n : Nat) : Prop where
  tick : ∀ p, Rings.live s k p (n+1) → Tick s k n p
  single : ∀ p q, Rings.changed s k n p → Rings.changed s k n q → p = q

def Inv (s : TraceStates) (k n : Nat) (p : Rings.Pipe) : Prop :=
  Rings.live s k p n → Rings.count s (k+n) p ≤ Rings.capacity ∧
    ((Closed s k p n ∧ Lag s k p n 0) ∨
      ∃ j e, Open s k p j n e ∧ Lag s k p n e ∧ e ≤ Rings.count s (k+n) p)

theorem Tick.notHead (h : Tick s k n p) (site : HeadSite s (k+n) p) :
    ∃ e, Closed s k p n ∧ Advance s (k+n) p e := by
  cases h with
  | quiet no _ => exact absurd site no
  | put no _ _ => exact absurd site no
  | raise no _ _ => exact absurd site no
  | advance _ c a => exact ⟨_,c,a⟩
  | lower no _ _ => exact absurd site no

theorem Open.restrict {j e : Nat} (h : Open s k p j (n+1) e) (lt : j < n) : Open s k p j n e :=
  ⟨lt,h.2.1,h.2.2.1,fun u lo hi => h.2.2.2 u lo (Nat.lt_succ_of_lt hi)⟩

theorem Open.extend {j e : Nat} (h : Open s k p j n e) (quiet : Quiet s (k+n) p) :
    Open s k p j (n+1) e := by
  refine ⟨Nat.lt_succ_of_lt h.1,h.2.1,h.2.2.1,fun u lo hi => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
  · exact h.2.2.2 u lo lt
  · exact quiet

theorem Closed.next (closed : Closed s k p n) (no : ¬ HeadSite s (k+n) p) :
    Closed s k p (n+1) := by
  intro j e o
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ o.1) with lt | rfl
  · exact closed j e (o.restrict lt)
  · exact no o.2.1

theorem Advance.unique {e e' : Nat} (a : Advance s t p e) (b : Advance s t p e') : e = e' := by
  have h : (head s t p + e) % 4096 = (head s t p + e') % 4096 := a.hd.symm.trans b.hd
  have p1 := a.pos
  have p2 := b.pos
  have c1 : e ≤ 4096 := a.cap
  have c2 : e' ≤ 4096 := b.cap
  omega

theorem open_unique (ticks : ∀ u < n, Ticks s k u) (live : Rings.live s k p n)
    {j j' e e' : Nat} (o : Open s k p j n e) (o' : Open s k p j' n e') : j = j' ∧ e = e' := by
  have nest : ∀ {a b ea eb : Nat}, Open s k p a n ea → Open s k p b n eb → a < b → False := by
    intro a b ea eb oa ob lt
    have liveb : Rings.live s k p (b+1) := live_mono (Nat.succ_le_of_lt ob.1) live
    obtain ⟨_,closed,_⟩ := ((ticks b ob.1).tick p liveb).notHead ob.2.1
    exact closed a ea ⟨lt,oa.2.1,oa.2.2.1,fun u lo hi => oa.2.2.2 u lo (Nat.lt_trans hi ob.1)⟩
  rcases Nat.lt_trichotomy j j' with lt | rfl | gt
  · exact (nest o o' lt).elim
  · exact ⟨rfl,o.2.2.1.unique o'.2.2.1⟩
  · exact (nest o' o gt).elim

theorem Inv.start (zero : Rings.count s k p = 0) (h0 : head s k p = 0) : Inv s k 0 p := by
  intro _
  refine ⟨?_,.inl ⟨fun j e o => Nat.not_lt_zero _ o.1,Lag.start h0⟩⟩
  show Rings.count s k p ≤ Rings.capacity
  rw [zero]
  exact Nat.zero_le _

theorem Inv.next (ticks : ∀ u < n+1, Ticks s k u) (inv : Inv s k n p)
    (live : Rings.live s k p (n+1)) :
    Rings.count s (k+(n+1)) p ≤ Rings.capacity ∧
    (∀ j < Rings.count s (k+n) p,
      Rings.cell s (k+(n+1)) p (slot s k p n j) = Rings.cell s (k+n) p (slot s k p n j)) ∧
    Inv s k (n+1) p := by
  obtain ⟨bound,state⟩ := inv live.1
  have slotLt : ∀ j, slot s k p n j < Rings.capacity := fun _ => Nat.mod_lt _ (by decide)
  have tick := (ticks n (Nat.lt_succ_self n)).tick p live
  have earlier : ∀ u < n, Ticks s k u := fun u hu => ticks u (Nat.lt_succ_of_lt hu)
  show Rings.count s (k+n+1) p ≤ Rings.capacity ∧
    (∀ j < Rings.count s (k+n) p,
      Rings.cell s (k+n+1) p (slot s k p n j) = Rings.cell s (k+n) p (slot s k p n j)) ∧
    (Rings.live s k p (n+1) → Rings.count s (k+n+1) p ≤ Rings.capacity ∧
      ((Closed s k p (n+1) ∧ Lag s k p (n+1) 0) ∨
        ∃ j e, Open s k p j (n+1) e ∧ Lag s k p (n+1) e ∧ e ≤ Rings.count s (k+n+1) p))
  cases tick with
  | quiet no qt =>
    have small : Rings.count s (k+n+1) p ≤ Rings.capacity := by rw [qt.cnt]; exact bound
    refine ⟨small,fun j _ => qt.cells _ (slotLt j),fun _ => ⟨small,?_⟩⟩
    rcases state with ⟨closed,lag⟩ | ⟨j,e,o,lag,le⟩
    · exact .inl ⟨closed.next no,lag.quiet (fun _ => qt.hd) qt.cnt⟩
    · refine .inr ⟨j,e,o.extend qt,lag.quiet (fun _ => qt.hd) qt.cnt,?_⟩
      rw [qt.cnt]
      exact le
  | put no closed pt =>
    have lag : Lag s k p n 0 := by
      rcases state with ⟨_,lag⟩ | ⟨j,e,o,_,_⟩
      · exact lag
      · exact (closed j e o).elim
    obtain ⟨i,room,others⟩ := pt.cells
    have small : Rings.count s (k+n+1) p ≤ Rings.capacity := by rw [pt.cnt]; exact bound
    refine ⟨small,fun j hj => others _ (slotLt j) ?_,
      fun _ => ⟨small,.inl ⟨closed.next no,lag.quiet (fun _ => pt.hd) pt.cnt⟩⟩⟩
    rw [lag.eq live.1]
    exact (append_apart hj room).symm
  | raise no closed r =>
    have lag : Lag s k p n 0 := by
      rcases state with ⟨_,lag⟩ | ⟨j,e,o,_,_⟩
      · exact lag
      · exact (closed j e o).elim
    exact ⟨r.bound,fun j _ => r.cells _ (slotLt j),
      fun _ => ⟨r.bound,.inl ⟨closed.next no,lag.grow (fun _ => r.hd) r.grow⟩⟩⟩
  | advance site closed a =>
    rename_i e
    have lag : Lag s k p n 0 := by
      rcases state with ⟨_,lag⟩ | ⟨j,e,o,_,_⟩
      · exact lag
      · exact (closed j e o).elim
    have z : Rings.count s (k+n) p - Rings.count s (k+(n+1)) p = 0 := by
      show Rings.count s (k+n) p - Rings.count s (k+n+1) p = 0
      rw [a.cnt, Nat.sub_self]
    have step := lag.step (e := e) (fun _ => a.hd) (by rw [z]; exact Nat.zero_le _)
    rw [z, Nat.zero_add, Nat.sub_zero] at step
    have small : Rings.count s (k+n+1) p ≤ Rings.capacity := by rw [a.cnt]; exact bound
    have le : e ≤ Rings.count s (k+n+1) p := by rw [a.cnt]; exact a.le
    exact ⟨small,fun j _ => a.cells _ (slotLt j),
      fun _ => ⟨small,.inr ⟨n,e,⟨Nat.lt_succ_self n,site,a,
        fun u lo hi => absurd hi (Nat.not_lt.mpr lo)⟩,step,le⟩⟩⟩
  | lower no o low =>
    rename_i j e
    obtain ⟨j0,e0,o0,lag,le⟩ : ∃ j e, Open s k p j n e ∧ Lag s k p n e ∧
        e ≤ Rings.count s (k+n) p := by
      rcases state with ⟨closed,_⟩ | h
      · exact (closed j e o).elim
      · exact h
    obtain ⟨_,same⟩ := open_unique earlier live.1 o0 o
    rw [same] at lag le
    have pos := o.2.2.1.pos
    have cnt := low.cnt
    have δ : Rings.count s (k+n) p - Rings.count s (k+(n+1)) p = e := by
      show Rings.count s (k+n) p - Rings.count s (k+n+1) p = e
      rw [cnt]
      omega
    have step := lag.keep (fun _ => low.hd) (Nat.le_of_eq δ)
    rw [δ, Nat.sub_self] at step
    have small : Rings.count s (k+n+1) p ≤ Rings.capacity := by rw [cnt]; omega
    refine ⟨small,fun j _ => low.cells _ (slotLt j),fun _ => ⟨small,.inl ⟨?_,step⟩⟩⟩
    intro j' e' o'
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ o'.1) with lt | rfl
    · have qt := o'.2.2.2 n lt (Nat.lt_succ_self n)
      have := qt.cnt
      rw [cnt] at this
      omega
    · exact no o'.2.1

theorem journal_of_ticks (zero : ∀ p, Rings.count s k p = 0) (h0 : ∀ p, head s k p = 0) :
    ∀ n, (∀ u < n, Ticks s k u) → Rings.Journal s k n ∧ ∀ p, Inv s k n p := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _),fun p => Inv.start (zero p) (h0 p)⟩
  | succ n ih =>
    intro ticks
    obtain ⟨journal,inv⟩ := ih fun u hu => ticks u (Nat.lt_succ_of_lt hu)
    have step : Rings.Step s k n :=
      ⟨fun p live => (Inv.next ticks (inv p) live).1,
       fun p live => (Inv.next ticks (inv p) live).2.1,
       (ticks n (Nat.lt_succ_self n)).single⟩
    exact ⟨Journal.succ journal step,fun p live => (Inv.next ticks (inv p) live).2.2 live⟩

end Kernel.Proofs.Direct.ProcessRings
