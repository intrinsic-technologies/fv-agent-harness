import Harness.Proofs.ServiceDecodeInvoke
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

namespace Fields
variable {v : Member} {vs : List Member} {ks : List Nat} {obj : Nat} {f g : Index}

theorem Header.move (h : Header m i j n) (d : Changed m m' P) (off : TableAway P) :
    Header m' i j n := by
  have := h.step
  have := h.bound
  have table : ∀ l, 0x1008a7750 ≤ l → l < 0x1009e7770 → ¬ P l :=
    fun l lo hi => off l lo (by omega)
  exact ⟨h.step,h.bound,h.small,d.table table (by omega) (by decide) h.tag,
    d.table table (by omega) (by decide) h.next⟩

theorem Children.move (h : Children m stop i ks) (d : Changed m m' P) (off : TableAway P) :
    Children m' stop i ks := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact .cons (hd.move d off) ih

theorem Members.move (h : Members m stop i vs) (d : Changed m m' P) (off : TableAway P) :
    Members m' stop i vs := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact .cons ⟨hd.index,hd.row.transport d off,hd.header.move d off,
      fun x => (hd.children x).move d off⟩ ih

def Below (f : Index) (n : Nat) := ∀ k, f.get k < n

omit [Bindings] in
theorem Below.selectKey (h : Below f n) (small : v.index < n)
    (ok : select obj k f v = some g) : Below g n := by
  have : Below (put f k v.index) n := by
    intro l; unfold put; dsimp; split
    · exact small
    · exact h l
  unfold select at ok
  split at ok
  · split at ok
    · split at ok <;> cases ok; exact h
    · contradiction
  · split at ok
    · split at ok <;> cases ok; exact h
    · cases ok; exact this

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Members.indices (h : Members m stop i vs) (limit : stop ≤ n) (init : Below f n)
    (ok : reduce obj f vs = some g) : Below g n := by
  induction h generalizing f with
  | nil => rw [reduce] at ok; cases ok; exact init
  | cons hd tail ih =>
    rw [reduce] at ok
    obtain ⟨v,step,rest⟩ := Option.bind_eq_some_iff.mp ok
    have := hd.header.step
    have := tail.range.1
    unfold advance at step
    exact ih (init.selectKey (by rw [← hd.index]; omega) step) rest

end Fields

structure ValueRow where
  kind : Nat
  next : Nat
  string : Option Bytes
  members : List Fields.Member

structure Table where
  limit : Nat
  row : Nat → ValueRow

structure Contains (m : σ) (d : Table) : Prop where
  bound : d.limit ≤ 65537
  live : 0 < d.limit
  zero : (d.row 0).kind = 0
  tag : ∀ i, i < d.limit → field32 m (cell i 0) (d.row i).kind
  string : ∀ i, i < d.limit → MaybeString m i (d.row i).string
  link : ∀ i, 0 < i → i < d.limit → Fields.Header m i (d.row i).next (d.row i).kind
  top : ∀ i, 0 < i → i < d.limit → (d.row i).next ≤ d.limit
  members : ∀ i, i < d.limit → (d.row i).kind = 1 →
    Fields.Members m (d.row i).next (i+1) (d.row i).members

variable {d : Table} {f : Fields.Index}

theorem MaybeString.move (h : MaybeString m i opt) (small : i ≤ 65536)
    (ch : Changed m m' P) (off : TableAway P) : MaybeString m' i opt := by
  have := cell_nat small (k := 0) (by decide)
  cases h with
  | other ne =>
    apply MaybeString.other
    rw [ch.load _ _ (by omega) (fun j lo hi => off j (by omega) (by omega))]
    exact ne
  | string tag text =>
    exact .string (ch.table (fun j lo hi => off j lo (by omega)) small (by decide) tag)
      (text.transport ch off)

theorem Contains.move (h : Contains m d) (ch : Changed m m' P) (off : TableAway P) :
    Contains m' d := by
  have := h.bound
  exact ⟨h.bound,h.live,h.zero,
    fun i hi => ch.table (fun j lo hi => off j lo (by omega)) (by omega) (by decide) (h.tag i hi),
    fun i hi => (h.string i hi).move (by omega) ch off,
    fun i pos hi => (h.link i pos hi).move ch off,h.top,
    fun i hi obj => (h.members i hi obj).move ch off⟩

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Contains.object (h : Contains m d) (pos : 0 < i) (hi : i < d.limit) :
    Fields.ObjectInput m i (d.row i).kind (d.row i).members := by
  have row := h.link i pos hi
  have := h.bound
  refine ⟨by omega,row.small,row.tag,fun obj => ⟨(d.row i).next,?_,h.members i hi obj⟩⟩
  rw [obj] at row; exact row

def Table.fields (d : Table) (i : Nat) := Fields.unpack i (d.row i).kind (d.row i).members

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Contains.below (h : Contains m d) (pos : 0 < i) (hi : i < d.limit)
    (ok : d.fields i = some f) : Fields.Below f d.limit := by
  unfold Table.fields Fields.unpack at ok
  split at ok
  · next obj =>
    exact (h.members i hi obj).indices (h.top i pos hi) (fun _ => h.live) ok
  · contradiction

end JobChannel.HTTPS.Agent.ServiceElf.Decode
