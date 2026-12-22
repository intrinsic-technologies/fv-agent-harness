import Harness.Proofs.ServiceHistoryRep

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
open _root_.JobChannel.Harness
variable {h : History.State} {id : Bytes} {ids : List Bytes} {items : List Item} {it : Item}

def Free (P : Nat → Prop) (lo hi : Nat) := ∀ j, lo ≤ j → j < hi → ¬ P j

omit [Bindings] in
theorem Free.part {lo hi : Nat} (f : Free P lo hi) (l : lo ≤ i) (r : j ≤ hi) : Free P i j :=
  fun _ a b => f _ (Nat.le_trans l a) (Nat.lt_of_lt_of_le b r)

theorem Tools.move (r : Tools m) (d : Delta m m' P) (f : Free P 0x10002e040 0x10002e078) :
    Tools m' := by
  intro t
  have p := tableRange t
  exact (d.load _ _ (by omega) (f.part p.1 p.2)).trans (r t)

theorem Identity.move (r : Identity m i id) (d : Delta m m' P)
    (f : Free P (idPtr i).toNat ((idPtr i).toNat + 65)) : Identity m' i id := by
  have bound := r.index
  have pos := idAddr i r.index
  have a : (idPtr i + 1).toNat = (idPtr i).toNat + 1 := addr _ 1 (by omega)
  have lim := r.size
  exact ⟨r.index,lim,(d.load _ _ (by omega) (f.part (Nat.le_refl _) (by omega))).trans r.len,
    d.bytes r.data (by omega) (f.part (by omega) (by omega))⟩

theorem Seen.move (r : Seen m ids) (d : Delta m m' P)
    (f : Free P 0x100866740 0x1008a7744) : Seen m' ids := by
  refine ⟨(d.load _ _ (by decide) (f.part (by decide) (by decide))).trans r.count,r.small,?_⟩
  intro i hi
  have lim := r.small
  have pos := idAddr i (by omega)
  exact (r.records i hi).move d (f.part (by omega) (by omega))

theorem Action.move (r : Action m i it) (d : Delta m m' P)
    (entry : Free P (actionPtr i).toNat ((actionPtr i).toNat + 16))
    (batch : Free P 0x1003666b0 0x1004666b0)
    (names : Free P 0x100866740 0x1008a7740) : Action m' i it := by
  have pos := actionAddr i r.index
  have p4 : (actionPtr i + 4).toNat = (actionPtr i).toNat + 4 := addr _ 4 (by omega)
  have p8 : (actionPtr i + 8).toNat = (actionPtr i).toNat + 8 := addr _ 8 (by omega)
  have p12 : (actionPtr i + 12).toNat = (actionPtr i).toNat + 12 := addr _ 12 (by omega)
  refine ⟨r.index,(d.load _ _ (by omega)
      (entry.part (Nat.le_refl _) (by omega))).trans r.kind,?_,
    (d.load _ _ (by omega) (entry.part (by omega) (by omega))).trans r.size,?_⟩
  · intro a eq
    obtain ⟨k,v,rec⟩ := r.id a eq
    have sz := rec.index
    have ptr := idAddr k sz
    exact ⟨k,(d.load _ _ (by omega) (entry.part (by omega) (by omega))).trans v,
      rec.move d (names.part (by omega) (by omega))⟩
  obtain ⟨n,v,lim,data⟩ := r.bytes
  have b : (bump batchPtr n).toNat = 0x1003666b0 + n :=
    addr _ _ (by change 0x1003666b0 + n < 2^64; omega)
  exact ⟨n,(d.load _ _ (by omega) (entry.part (by omega) (by omega))).trans v,lim,
    d.bytes data (by omega) (batch.part (by omega) (by omega))⟩

theorem Pending.move (r : Pending m items) (d : Delta m m' P)
    (f : Free P 0x1003666b0 0x100466730)
    (names : Free P 0x100866740 0x1008a7740) : Pending m' items := by
  refine ⟨(d.load _ _ (by decide) (f.part (by decide) (by decide))).trans r.count,r.small,?_⟩
  intro i hi
  have lim := r.small
  have pos := actionAddr i (by omega)
  exact (r.records i hi).move d (f.part (by omega) (by omega))
    (f.part (by decide) (by decide)) names

theorem Projection.move (r : Projection m bs) (d : Delta m m' P)
    (f : Free P 0x1001666a0 0x1003666a4) : Projection m' bs := by
  have pos : projectPtr.toNat = 0x1001666a0 := rfl
  have lim := r.small
  exact ⟨(d.load _ _ (by decide) (f.part (by decide) (by decide))).trans r.count,
    lim,d.bytes r.data (by omega) (f.part (by omega) (by omega))⟩

theorem HistoryBytes.move (r : HistoryBytes m bs) (d : Delta m m' P)
    (f : Free P 0x100466730 (0x100466740 + bs.length)) : HistoryBytes m' bs := by
  have pos : providerPtr.toNat = 0x100466740 := rfl
  have lim := r.small
  exact ⟨(d.load _ _ (by decide) (f.part (by decide)
    (by change 0x100466730 + 4 ≤ _; omega))).trans r.count,
    lim,d.bytes r.data (by omega) (f.part (by omega) (by omega))⟩

theorem Fields.move (r : Fields m h) (d : Delta m m' P)
    (f : Free P 0x100166698 0x1008a7744) : Fields m' h := by
  have lim := r.hist.small
  exact ⟨r.proj.move d (f.part (by decide) (by decide)),
    r.hist.move d (f.part (by decide) (by omega)),r.seen.move d (f.part (by decide) (by decide)),
    fun xs eq => (r.pending xs eq).move d (f.part (by decide) (by decide))
      (f.part (by decide) (by decide)),r.first⟩

theorem Rep.move (r : Rep m h) (d : Delta m m' P)
    (f : Free P 0x100166694 0x1008a7744) : Rep m' h :=
  ⟨(d.load _ _ (by decide) (f.part (by decide) (by decide))).trans r.state,
    fun a b => (r.fields a b).move d (f.part (by decide) (by decide))⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
