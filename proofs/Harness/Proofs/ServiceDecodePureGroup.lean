import Harness.Proofs.ServiceDecodePureRange
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Pure
open _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Tools (ws)
variable {raw key xs tail : Bytes} {book book' : Archive} {i j a n k stop limit : Nat}
  {r : Kid} {f : Parent} {fs : List Parent} {ks : List Kid} {o : Atom.Output} {again : Resume}

structure Group (raw : Bytes) (book : Archive) (f : Parent) (i j : Nat) : Prop where
  lt : f.index < i
  kind : f.kind = 1 ∨ f.kind = 2
  range : Range raw book (f.index+1) i
  ordered : Ordered (f.index+1) i 0 f.kids
  live : ∀ x ∈ f.kids, f.index < x.index ∧ x.index < i ∧ (book x.index).toKid = x
  before : ∀ x ∈ f.kids, x.stop < j

theorem Group.move (h : Group raw book f i j)
    (agree : ∀ l, l < i → book' l = book l) (le : j ≤ k) : Group raw book' f i k := by
  refine ⟨h.lt,h.kind,h.range.move (fun l _ lt => agree l lt),h.ordered,?_,?_⟩
  · intro x mem
    obtain ⟨lo,hi,row⟩ := h.live x mem
    rw [agree _ hi]
    exact ⟨lo,hi,row⟩
  · exact fun x mem => Nat.lt_of_lt_of_le (h.before x mem) le

private theorem appendOrdered (p : Ordered i n a ks) (idx : r.index = n)
    (first : a ≤ r.start) (before : ∀ q ∈ ks, q.stop < r.start) :
    Ordered i r.next a (ks ++ [r]) := by
  induction p with
  | nil => exact .cons idx first .nil
  | @cons i n a q qs ix space _ ih =>
    exact .cons ix space (ih idx (before q (.head _)) (fun t ht => before t (.tail _ ht)))

theorem Group.add (h : Group raw book f r.index r.start)
    (tree : Range raw book r.index r.next) (eq : (book r.index).toKid = r)
    (step : r.index < r.next) (lt : r.start < r.stop) (more : r.stop < j) :
    Group raw book {f with kids := f.kids ++ [r]} r.next j := by
  refine ⟨Nat.lt_trans h.lt step,h.kind,h.range.join tree (Nat.le_of_lt step),
    appendOrdered h.ordered rfl (Nat.zero_le _) h.before,?_,?_⟩
  · intro x mem
    rcases List.mem_append.mp mem with prior | last
    · obtain ⟨lo,hi,row⟩ := h.live x prior
      exact ⟨lo,Nat.lt_trans hi step,row⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨h.lt,step,eq⟩
  · intro x mem
    rcases List.mem_append.mp mem with prior | last
    · exact Nat.lt_trans (h.before x prior) (Nat.lt_trans lt more)
    · obtain rfl := List.mem_singleton.mp last
      exact more

def Prepared (raw : Bytes) (book : Archive) (i j : Nat) (key : Bytes) : List Parent → Prop
  | [] => i = 1 ∧ ws (raw.take j) = []
  | f :: fs =>
    Group raw book f i j ∧ Before raw f.kind f.start f.kids key j (64-(fs.length+1)) ∧
    Prepared raw book f.index f.start f.key fs

theorem Prepared.move (h : Prepared raw book i j key fs)
    (agree : ∀ l, l < i → book' l = book l) : Prepared raw book' i j key fs := by
  induction fs generalizing i j key with
  | nil => exact h
  | cons f fs ih =>
    rw [Prepared] at h ⊢
    obtain ⟨group,label,up⟩ := h
    exact ⟨group.move agree (Nat.le_refl _),label,
      ih up (fun _ lt => agree _ (Nat.lt_trans lt group.lt))⟩

def Due (raw : Bytes) (book : Archive) (i j : Nat) : List Parent → Prop
  | [] => i = 1 ∧ j = 0
  | f :: fs =>
    Group raw book f i j ∧ Family raw f.kind f.start f.kids j (64-(fs.length+1)) ∧
    Prepared raw book f.index f.start f.key fs

structure ClosedRow (raw : Bytes) (book : Archive) (i : Nat)
    (fs : List Parent) (r : Kid) (xs : Bytes) : Prop where
  pos : Position raw r.stop xs
  up : Prepared raw book r.index r.start r.key fs
  tree : Range raw book r.index r.next
  row : (book r.index).toKid = r
  leaf : Leaf raw r.start r.stop r.value (64-fs.length)
  lt : r.start < r.stop
  step : r.index < r.next
  next : r.next = i+1

def Valid (raw : Bytes) : Plan → Prop
  | none => True
  | some (book,limit) => ArchiveValid raw book limit

def Continuation (raw : Bytes) (i : Nat) (again : Resume) : Prop :=
  ∀ {j book} {fs : List Parent} {xs}, fs.length < 64 → Position raw j xs → Due raw book i j fs →
    Valid raw (again book i fs xs)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Pure
