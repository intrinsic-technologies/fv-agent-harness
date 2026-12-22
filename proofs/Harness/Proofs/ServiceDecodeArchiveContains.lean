import Harness.Proofs.ServiceDecodeDocArchive

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
open _root_.JobChannel.Harness X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Provider (Value)
variable {σ : Type} [PhysicalMemory σ] {m : σ} {raw : Bytes} {book : Archive}
  {i j k a stop limit : Nat} {ks : List Kid} {r : Kid}

theorem Archive.row (pos : 0 < i) :
    (book.table limit).row i =
      ⟨(book i).kind, (book i).next, (book i).string, (book i).kids.map book.member⟩ := by
  simp only [Archive.table, ite_eq_right (Nat.ne_of_gt pos)]

theorem Complete.header (c : Complete m raw book limit) (lo : 0 < i) (hi : i < limit) :
    Fields.Header m i (book i).next (book i).kind := by
  have h := c.shape i lo hi
  have d := c.stored i lo hi
  have step := h.advance
  have tag := d.tag
  have link := d.link.nextField
  rw [c.index i lo hi] at step tag link
  exact ⟨step,Nat.le_trans (c.below i lo hi) c.upper,h.meaning.small,tag,link⟩

structure ChildAt (book : Archive) (limit : Nat) (r : Kid) : Prop where
  pos : 0 < r.index
  live : r.index < limit
  same : (book r.index).toKid = r

theorem Complete.childAt (c : Complete m raw book limit) (lo : 0 < i) (hi : i < limit)
    (mem : r ∈ (book i).kids) : ChildAt book limit r := by
  obtain ⟨l,u,same⟩ := c.kids i lo hi r mem
  exact ⟨Nat.lt_trans lo l,Nat.lt_of_lt_of_le u (c.below i lo hi),same⟩

theorem ChildAt.header (p : ChildAt book limit r) (c : Complete m raw book limit) :
    Fields.Header m r.index r.next r.kind := by
  have h := c.header p.pos p.live
  rw [p.same] at h
  exact h

theorem Complete.order (c : Complete m raw book limit) (lo : 0 < i) (hi : i < limit) :
    Ordered (i+1) (book i).next 0 (book i).kids := by
  have rows := (c.shape i lo hi).ordered
  rw [c.index i lo hi] at rows
  exact rows

theorem Ordered.children (ord : Ordered i stop a ks) (c : Complete m raw book limit)
    (good : ∀ r ∈ ks, ChildAt book limit r) :
    Fields.Children m stop i (ks.map Kid.kind) := by
  induction ord with
  | nil => exact .nil
  | @cons i n a r rs idx _ _ ih =>
    subst i
    exact .cons ((good r (.head _)).header c) (ih (fun k hk => good k (.tail _ hk)))

theorem Ordered.members (ord : Ordered i stop a ks) (c : Complete m raw book limit)
    (good : ∀ r ∈ ks, ChildAt book limit r)
    (keys : ∀ r ∈ ks, Fields.KeyRow m r.index r.key) :
    Fields.Members m stop i (ks.map book.member) := by
  induction ord with
  | nil => exact .nil
  | @cons i n a r rs idx _ _ ih =>
    subst i
    have p := good r (.head _)
    refine .cons ⟨rfl,keys r (.head _),p.header c,?_⟩
      (ih (fun k hk => good k (.tail _ hk)) (fun k hk => keys k (.tail _ hk)))
    intro _
    have rows := c.order p.pos p.live
    rw [p.same] at rows
    exact rows.children c (fun _ h => c.childAt p.pos p.live h)

theorem Complete.strings (c : Complete m raw book limit) (lo : 0 < i) (hi : i < limit) :
    MaybeString m i (book i).string := by
  have hd := c.header lo hi
  have meaning := (c.shape i lo hi).meaning
  cases eq : (book i).string with
  | none =>
    apply MaybeString.other
    intro tag
    have same := congrArg BitVec.toNat (hd.tag.symm.trans tag)
    rw [u32_nat (Nat.lt_trans hd.small (by decide))] at same
    have yes := meaning.string.mp same
    rw [eq] at yes
    contradiction
  | some bs =>
    have kind := meaning.string.mpr (by rw [eq]; rfl)
    have data := (c.stored i lo hi).data bs eq
    rw [c.index i lo hi] at data
    exact .string (kind ▸ hd.tag) data

theorem Complete.contains (c : Complete m raw book limit) : Contains m (book.table limit) := by
  refine ⟨c.upper,Nat.lt_trans (by decide : 0 < 1) c.lower,rfl,?_,?_,?_,?_,?_⟩
  · intro i hi
    by_cases zero : i = 0
    · subst i
      exact c.sentinel
    · have lo := Nat.pos_of_ne_zero zero
      rw [Archive.row lo]
      exact (c.header lo hi).tag
  · intro i hi
    by_cases zero : i = 0
    · subst i
      apply MaybeString.other
      change memLoad m 0x1008a7750 32 ≠ 3
      rw [c.sentinel]
      decide
    · have lo := Nat.pos_of_ne_zero zero
      rw [Archive.row lo]
      exact c.strings lo hi
  · intro i lo hi
    rw [Archive.row lo]
    exact c.header lo hi
  · intro i lo hi
    rw [Archive.row lo]
    exact c.below i lo hi
  · intro i hi obj
    have lo : 0 < i := by
      apply Nat.pos_of_ne_zero
      intro z
      subst i
      exact Nat.zero_ne_one obj
    rw [Archive.row lo] at obj ⊢
    exact (c.order lo hi).members c (fun _ h => c.childAt lo hi h)
      ((c.stored i lo hi).names obj)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
