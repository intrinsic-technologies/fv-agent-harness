import Kernel.Proofs.KernelTables.RuntimeFdTables
import X86Proofs.Refine.Lemma.Store
import X86Proofs.Refine.Lemma.Frames

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

namespace Kernel.Proofs.KernelObjects.FdPipe.Linked

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Refine Prelude Kernel.Proofs.SymbolRegions

def inodeRefs (n : Nat) : Word := BitVec.ofNat 64 (0x222b00 + 0x2068 * n)

theorem store_frame (m : Ram) (a : Word) {w : Nat} (v : BitVec w) (low : a.toNat + w / 8 ≤ 2 ^ 64) :
    RamWriteFrame m (memStore m a v) [⟨a.toNat, w / 8⟩] :=
  (RamWriteFrame.refl _ _).memStore _ ⟨_, List.mem_singleton_self _, Nat.le_refl _, Nat.le_refl _, low⟩

theorem load_apart {m : Ram} {a b : Word} {w k : Nat} (v : BitVec w) (ha : a.toNat + w / 8 ≤ 2 ^ 64)
    (hb : b.toNat + k / 8 ≤ 2 ^ 64)
    (h : a.toNat + w / 8 ≤ b.toNat ∨ b.toNat + k / 8 ≤ a.toNat) :
    memLoad (memStore m a v) b k = memLoad m b k :=
  memLoad_memStore_of_rangeApart _ _ _ _ _ (RangeApart.of_toNat ha hb h)

theorem preserves_of_view {m m' : Ram} (present : ∀ x : Word, (m[x]?).isSome → (m'[x]?).isSome)
    (slots : ∀ p fd, slotNumber m p fd ≤ 128 → slotNumber m' p fd ≤ 128)
    (files : ∀ j, ((openFile m' j).refs = 0 ∧ (openFile m' j).kind ≠ 1) ∨
      ((openFile m' j).kind = (openFile m j).kind ∧ (openFile m' j).obj = (openFile m j).obj ∧
        ((openFile m' j).refs ≠ 0 → (openFile m j).refs ≠ 0)))
    (pipes : FdTables m → ∀ q, (pipeHeader m' q).used ≠ 0 →
      (pipeHeader m' q).head < 4096 ∧ (pipeHeader m' q).count ≤ 4096) :
    PreservesTables m m' := by
  have excl (n : Nat) (h : ExcludesAt n m) : ExcludesAt n m' := by
    intro j hk
    rcases files j with ⟨-, hne⟩ | ⟨hkind, hobj, -⟩
    · exact absurd hk hne
    · rw [hobj]; exact h j (hkind ▸ hk)
  refine ⟨fun h => ⟨fun r hr j hj => present _ (h.present r hr j hj),
    fun p fd => slots p fd (h.slots p fd), fun j hj => ?_, fun q hq => ?_,
    fun n hn => excl n (h.fileExclusion n hn)⟩, fun n _ => excl n⟩
  · rcases files j with ⟨h0, -⟩ | ⟨hkind, hobj, hlive⟩
    · exact absurd h0 hj
    · rw [hkind, hobj]; exact h.objects j (hlive hj)
  · obtain ⟨h1, h2⟩ := pipes h q hq
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [pipeHeader_eq]; exact BitVec.isLt _
    · rw [pipeHeader_eq]; exact BitVec.isLt _

theorem PreservesTables.trans {m a b : Ram} (h : PreservesTables m a) (g : PreservesTables a b) :
    PreservesTables m b := ⟨g.1 ∘ h.1, fun n hn => g.2 n hn ∘ h.2 n hn⟩

theorem PreservesTables.refl (m : Ram) : PreservesTables m m := ⟨id, fun _ _ => id⟩

theorem PreservesTables.of_frame {m m' : Ram} {ws : List MemoryRegion} (h : RamWriteFrame m m' ws)
    (ap : ReadsOutside ws fdInvSupport) : PreservesTables m m' :=
  ⟨FdTables.frame h ap, fun _ _ => ExcludesAt.frame h ap⟩

structure StoreView (m m' : Ram) (s n : Nat) : Prop where
  present : ∀ x : Word, (m[x]?).isSome → (m'[x]?).isSome
  same : ∀ (a : Word) (k : Nat), a.toNat + k / 8 ≤ 2 ^ 64 →
    (a.toNat + k / 8 ≤ s ∨ s + n ≤ a.toNat) → memLoad m' a k = memLoad m a k

theorem storeView (m : Ram) (a : Word) {w : Nat} (v : BitVec w) (low : a.toNat + w / 8 ≤ 2 ^ 64) :
    StoreView m (memStore m a v) a.toNat (w / 8) :=
  let F := store_frame m a v low
  ⟨F.present, fun _ _ h1 h2 => F.memLoad_eq ⟨h1, fun r hr => by
    obtain rfl := List.mem_singleton.mp hr; exact h2⟩⟩

macro "addr_omega" : tactic => `(tactic| (simp only [fileField_mod, pipeField_mod, slotField_mod]; (try simp (disch := omega) only [Nat.mod_eq_of_lt]); omega))

theorem StoreView.slot {m m' : Ram} {s n : Nat} (V : StoreView m m' s n) (p : Fin 16) (fd : Fin 32)
    (h : 0x20d210 + 0x390 * p.val + 0x308 + 4 * fd.val + 2 ≤ s ∨ s + n ≤ 0x20d210 + 0x390 * p.val + 0x308 + 4 * fd.val) :
    slotNumber m' p fd = slotNumber m p fd := by
  have := p.isLt; have := fd.isLt
  rw [slotNumber_eq, slotNumber_eq, V.same _ _ (by addr_omega) (by addr_omega)]

theorem StoreView.field {m m' : Ram} {s n : Nat} (V : StoreView m m' s n) (j : Fin 128) (off : Nat)
    (hoff : off ≤ 8) (h : 0x211d60 + 24 * j.val + off + 4 ≤ s ∨ s + n ≤ 0x211d60 + 24 * j.val + off) :
    (memLoad m' (fileField j off) 32).toNat = (memLoad m (fileField j off) 32).toNat := by
  have := j.isLt
  rw [V.same _ _ (by addr_omega) (by addr_omega)]

theorem StoreView.pipe {m m' : Ram} {s n : Nat} (V : StoreView m m' s n) (q : Fin 16) (off : Nat)
    (hoff : off ≤ 16) (h : 0x212960 + 0x1018 * q.val + off + 4 ≤ s ∨ s + n ≤ 0x212960 + 0x1018 * q.val + off) :
    (memLoad m' (pipeField q off) 32).toNat = (memLoad m (pipeField q off) 32).toNat := by
  have := q.isLt
  rw [V.same _ _ (by addr_omega) (by addr_omega)]

theorem refs_store (m : Ram) (i : Fin 128) (v : BitVec 32) (live : v ≠ 0 → (openFile m i).refs ≠ 0) :
    PreservesTables m (memStore m (fileField i 0) v) := by
  have hi := i.isLt
  have num : (fileField i 0).toNat = 0x211d60 + 24 * i.val + 0 := fileField_toNat (by omega)
  have V := storeView m (fileField i 0) v (by rw [num]; omega)
  rw [num] at V
  refine preserves_of_view V.present (fun p fd h => by
      rw [V.slot p fd (by have := p.isLt; have := fd.isLt; omega)]; exact h)
    (fun j => .inr ?_) (fun h q hq => ?_)
  · have := j.isLt
    refine ⟨V.field j 4 (by omega) (by omega), V.field j 8 (by omega) (by omega), fun hj => ?_⟩
    by_cases e : j = i
    · subst e
      refine live fun hv => hj ?_
      rw [openFile_eq, memLoad_memStore_same _ _ _ (by decide) (by decide), hv]; rfl
    · have : j.val ≠ i.val := fun h => e (Fin.ext h)
      rwa [openFile_eq, V.field j 0 (by omega) (by omega)] at hj
  · have := q.isLt
    have e : pipeHeader (memStore m (fileField i 0) v) q = pipeHeader m q := by
      simp only [pipeHeader_eq]
      congr 1 <;> exact V.pipe q _ (by omega) (by omega)
    rw [e] at hq ⊢
    exact ⟨(h.pipes q hq).1, (h.pipes q hq).2.1⟩

theorem kind_store (m : Ram) (i : Fin 128) (free : (openFile m i).refs = 0) :
    PreservesTables m (memStore m (fileField i 4) (0 : BitVec 32)) := by
  have hi := i.isLt
  have num : (fileField i 4).toNat = 0x211d60 + 24 * i.val + 4 := fileField_toNat (by omega)
  have V := storeView m (fileField i 4) (0 : BitVec 32) (by rw [num]; omega)
  rw [num] at V
  refine preserves_of_view V.present (fun p fd h => by
      rw [V.slot p fd (by have := p.isLt; have := fd.isLt; omega)]; exact h)
    (fun j => ?_) (fun h q hq => ?_)
  · have := j.isLt
    by_cases e : j = i
    · subst e
      refine .inl ⟨?_, ?_⟩
      · rw [openFile_eq, V.field j 0 (by omega) (by omega)]; exact free
      · show (memLoad _ (fileField j 4) 32).toNat ≠ 1
        rw [memLoad_memStore_same _ _ _ (by decide) (by decide)]; decide
    · have : j.val ≠ i.val := fun h => e (Fin.ext h)
      refine .inr ⟨V.field j 4 (by omega) (by omega), V.field j 8 (by omega) (by omega), fun hj => ?_⟩
      rwa [openFile_eq, V.field j 0 (by omega) (by omega)] at hj
  · have := q.isLt
    have e : pipeHeader (memStore m (fileField i 4) (0 : BitVec 32)) q = pipeHeader m q := by
      simp only [pipeHeader_eq]
      congr 1 <;> exact V.pipe q _ (by omega) (by omega)
    rw [e] at hq ⊢
    exact ⟨(h.pipes q hq).1, (h.pipes q hq).2.1⟩

theorem pipe_store (m : Ram) (p : Fin 16) (off : Nat) {w : Nat} (v : BitVec w) (hoff : off + w / 8 ≤ 20)
    (hdr : FdTables m → (pipeHeader (memStore m (pipeField p off) v) p).used ≠ 0 →
      (pipeHeader (memStore m (pipeField p off) v) p).head < 4096 ∧
      (pipeHeader (memStore m (pipeField p off) v) p).count ≤ 4096) :
    PreservesTables m (memStore m (pipeField p off) v) := by
  have hp := p.isLt
  have num : (pipeField p off).toNat = 0x212960 + 0x1018 * p.val + off := pipeField_toNat (by omega)
  have V := storeView m (pipeField p off) v (by rw [num]; omega)
  rw [num] at V
  refine preserves_of_view V.present (fun q fd h => by
      rw [V.slot q fd (by have := q.isLt; have := fd.isLt; omega)]; exact h)
    (fun j => .inr ?_) (fun h q hq => ?_)
  · have := j.isLt
    refine ⟨V.field j 4 (by omega) (by omega), V.field j 8 (by omega) (by omega), fun hj => ?_⟩
    rwa [openFile_eq, V.field j 0 (by omega) (by omega)] at hj
  · have := q.isLt
    by_cases e : q = p
    · subst e; exact hdr h hq
    · have : q.val ≠ p.val := fun h => e (Fin.ext h)
      have e : pipeHeader (memStore m (pipeField p off) v) q = pipeHeader m q := by
        simp only [pipeHeader_eq]
        congr 1 <;> exact V.pipe q _ (by omega) (by omega)
      rw [e] at hq ⊢
      exact ⟨(h.pipes q hq).1, (h.pipes q hq).2.1⟩

theorem readsOutside_tables {ws : List MemoryRegion}
    (h : ∀ w ∈ ws, ∀ r ∈ fdInvSupport, w.start + w.size ≤ r.start ∨ r.start + r.size ≤ w.start) :
    ReadsOutside ws fdInvSupport := by
  intro r hr
  have hs : (BitVec.ofNat 64 r.start).toNat = r.start ∧ r.start + r.size ≤ 2 ^ 64 := by
    rcases (show r = procsRegion ∨ r = ofilesRegion ∨ r = pipesRegion by
      simpa [fdInvSupport] using hr) with rfl | rfl | rfl <;> decide
  refine .inr ⟨by rw [hs.1]; exact hs.2, fun w hw => ?_⟩
  rw [hs.1]
  rcases h w hw r hr with h' | h' <;> omega

theorem fdInvSupport_cases {P : MemoryRegion → Prop} (h1 : P procsRegion) (h2 : P ofilesRegion)
    (h3 : P pipesRegion) : ∀ r ∈ fdInvSupport, P r := by
  intro r hr
  rcases (show r = procsRegion ∨ r = ofilesRegion ∨ r = pipesRegion by
    simpa [fdInvSupport] using hr) with rfl | rfl | rfl <;> assumption

namespace OfilePut

theorem addr_pipe (o : BitVec 32) (off : Nat) (_hoff : off ≤ 16) :
    o.setWidth 64 * 4120 + BitVec.ofNat 64 (0x212960 + off) = pipeField o.toNat off := by
  have h := o.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [pipeField, pipesRegion]
  bv_omega

theorem addr_inode (o : BitVec 32) :
    o.setWidth 64 * 8296 + 2239232 = inodeRefs o.toNat := by
  have h := o.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [inodeRefs]
  bv_omega

theorem pipeField_add (i off k : Nat) (h : 0x1018 * i + off + k < 0x10180) :
    pipeField i off + BitVec.ofNat 64 k = pipeField i (off + k) := by
  apply BitVec.eq_of_toNat_eq
  rw [pipeField_toNat (by omega), BitVec.toNat_add, pipeField_toNat (by omega), BitVec.toNat_ofNat]
  omega

theorem pipe_count_store (m : Ram) (p : Fin 16) (off : Nat) (hoff : off = 4 ∨ off = 8) (v : BitVec 32) :
    PreservesTables m (memStore m (pipeField p off) v) := by
  have hp := p.isLt
  refine pipe_store m p off v (by omega) fun h hu => ?_
  have same : ∀ k, k = 0 ∨ k = 12 ∨ k = 16 →
      memLoad (memStore m (pipeField p off) v) (pipeField p k) 32 = memLoad m (pipeField p k) 32 :=
    fun k hk => load_apart v (by rw [pipeField_toNat (by omega)]; omega)
      (by rw [pipeField_toNat (by omega)]; omega)
      (by rw [pipeField_toNat (by omega), pipeField_toNat (by omega)]; omega)
  rw [pipeHeader_eq] at hu ⊢
  rw [same 0 (by omega)] at hu
  rw [same 12 (by omega), same 16 (by omega)]
  have := h.pipes p (by rw [pipeHeader_eq]; exact hu)
  rw [pipeHeader_eq] at this
  exact ⟨this.1, this.2.1⟩

theorem pipe_free_store (m : Ram) (p : Fin 16) :
    PreservesTables m (memStore m (pipeField p 0) (0 : BitVec 32)) := by
  refine pipe_store m p 0 (0 : BitVec 32) (by decide) fun _ hu => absurd ?_ hu
  rw [pipeHeader_eq]
  show (memLoad (memStore m (pipeField p 0) (0 : BitVec 32)) (pipeField p 0) 32).toNat = 0
  rw [memLoad_memStore_same _ _ _ (by decide) (by decide)]; rfl

theorem pipe_reset_store (m : Ram) (p : Fin 16) :
    PreservesTables m (memStore m (pipeField p 12) (0 : BitVec 64)) := by
  have hp := p.isLt
  refine pipe_store m p 12 (0 : BitVec 64) (by decide) fun _ _ => ?_
  rw [pipeHeader_eq]
  refine ⟨?_, ?_⟩
  · show (memLoad (memStore m (pipeField p 12) (0 : BitVec 64)) (pipeField p 12) 32).toNat < 4096
    rw [memLoad_memStore_within _ _ 32 0 (BitVec.add_zero _).symm (by decide) (by decide) (by decide)]
    decide
  · show (memLoad (memStore m (pipeField p 12) (0 : BitVec 64)) (pipeField p 16) 32).toNat ≤ 4096
    rw [memLoad_memStore_within _ _ 32 4 (pipeField_add p 12 4 (by omega)).symm (by decide) (by decide)
      (by decide)]
    decide

end OfilePut

theorem slotField_add2 (c fd : Nat) (h : 0x390 * c + 0x308 + 4 * fd + 2 < 0x3900) :
    slotField c fd + 2 = BitVec.ofNat 64 (0x20d210 + 0x390 * c + 0x308 + 4 * fd + 2) := by
  rw [show (2 : Word) = BitVec.ofNat 64 2 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, slotField_toNat (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat]

theorem slot_clear (m : Ram) (c : Fin 16) (d : Fin 32) :
    PreservesTables m (memStore m (slotField c d) (0 : BitVec 16)) := by
  have hc := c.isLt
  have hd := d.isLt
  have num : (slotField c d).toNat = 0x20d210 + 0x390 * c.val + 0x308 + 4 * d.val :=
    slotField_toNat (by omega)
  have V := storeView m (slotField c d) (0 : BitVec 16) (by rw [num]; omega)
  rw [num] at V
  refine preserves_of_view V.present (fun p fd h => ?_) (fun j => .inr ?_) (fun h q hq => ?_)
  · have := p.isLt; have := fd.isLt
    by_cases e : p.val = c.val ∧ fd.val = d.val
    · rw [slotNumber_eq, show slotField p fd = slotField c d by rw [e.1, e.2],
        memLoad_memStore_same _ _ _ (by decide) (by decide)]
      decide
    · rw [V.slot p fd (by omega)]; exact h
  · have := j.isLt
    refine ⟨V.field j 4 (by omega) (by omega), V.field j 8 (by omega) (by omega), fun hj => ?_⟩
    rwa [openFile_eq, V.field j 0 (by omega) (by omega)] at hj
  · have := q.isLt
    have e : pipeHeader (memStore m (slotField c d) (0 : BitVec 16)) q = pipeHeader m q := by
      simp only [pipeHeader_eq]
      congr 1 <;> exact V.pipe q _ (by omega) (by omega)
    rw [e] at hq ⊢
    exact ⟨(h.pipes q hq).1, (h.pipes q hq).2.1⟩

theorem flag_store (m : Ram) (c : Fin 16) (d : Fin 32) (v : BitVec 8) :
    PreservesTables m (memStore m (slotField c d + 2) v) := by
  have hc := c.isLt
  have hd := d.isLt
  rw [slotField_add2 c d (by omega)]
  have num : (BitVec.ofNat 64 (0x20d210 + 0x390 * c.val + 0x308 + 4 * d.val + 2)).toNat =
      0x20d210 + 0x390 * c.val + 0x308 + 4 * d.val + 2 := by
    rw [BitVec.toNat_ofNat]; omega
  have V := storeView m _ v (by rw [num]; omega)
  rw [num] at V
  refine preserves_of_view V.present (fun p fd h => ?_) (fun j => .inr ?_) (fun h q hq => ?_)
  · have := p.isLt; have := fd.isLt
    rw [V.slot p fd (by omega)]; exact h
  · have := j.isLt
    refine ⟨V.field j 4 (by omega) (by omega), V.field j 8 (by omega) (by omega), fun hj => ?_⟩
    rwa [openFile_eq, V.field j 0 (by omega) (by omega)] at hj
  · have := q.isLt
    have e : pipeHeader (memStore m (BitVec.ofNat 64
        (0x20d210 + 0x390 * c.val + 0x308 + 4 * d.val + 2)) v) q = pipeHeader m q := by
      simp only [pipeHeader_eq]
      congr 1 <;> exact V.pipe q _ (by omega) (by omega)
    rw [e] at hq ⊢
    exact ⟨(h.pipes q hq).1, (h.pipes q hq).2.1⟩

end Kernel.Proofs.KernelObjects.FdPipe.Linked
