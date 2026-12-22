import Kernel.Proofs.LoaderSpanLayout

namespace Kernel.Proofs.Direct.PrepMap

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.GrubBoot
open LoaderSpan

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

abbrev Entry := PhysRange × UInt32

variable {l : Loader} {w : InitialWorld} {env : PlatformEnv} {m : Ram}
variable {e f : Entry} {i j : Nat} {r : PhysRange}

def lowRam : PhysRange := ⟨0x100000,0x3ff00000⟩
def highRam : PhysRange := ⟨0x100000000,0x3f00000000⟩

def Covers (e : Entry) (r : PhysRange) : Prop :=
  e.2 = 1 ∧ e.1.base.toNat ≤ r.base.toNat ∧
    r.base.toNat + r.size ≤ e.1.base.toNat + e.1.size

def Covered (l : Loader) (r : PhysRange) : Prop := ∃ e ∈ l.entries, Covers e r

theorem low_covered (h : l.Valid w env m) : Covered l lowRam :=
  h.memoryMap.2.2.2 _ (.head _)

theorem high_covered (h : l.Valid w env m) : Covered l highRam :=
  h.memoryMap.2.2.2 _ (.tail _ (.head _))

theorem map_length (h : l.Valid w env m) :
    0 < l.entries.length ∧ 24 * l.entries.length ≤ 4096 := by
  obtain ⟨_,mem,_⟩ := low_covered h
  exact ⟨List.length_pos_of_mem mem, by rw [Nat.mul_comm]; exact h.memoryMap.1⟩

theorem count (h : l.Valid w env m) :
    l.sources.length = 4 := h.modules.1

theorem map_ne_cmd (h : l.Valid w env m) : l.map ≠ l.cmd := by
  have dis : PhysRange.disjoint ⟨l.map,24*l.entries.length⟩ ⟨l.cmd,l.command.size+1⟩ :=
    separate (i := 1) (j := 2) h rfl rfl (by decide)
  intro eq
  change l.map.toNat + 24*l.entries.length ≤ l.cmd.toNat ∨
    l.cmd.toNat + (l.command.size+1) ≤ l.map.toNat at dis
  rw [eq] at dis
  have := (map_length h).1
  omega

def Conventional (l : Loader) (r : PhysRange) : Prop :=
  r.base.toNat < 0x100000 →
    ∃ e ∈ l.entries, e.2 = 1 ∧ e.1.base = 0 ∧ r.base.toNat + r.size ≤ e.1.size

theorem conventional_info (h : l.Valid w env m) : Conventional l ⟨l.info,52⟩ := by
  intro lo
  obtain ⟨e,he,k,b,s⟩ := h.spanLayout.2.2 ⟨l.info,52⟩ (.head _) lo
  refine ⟨e,he,k,b,?_⟩
  change l.info.toNat + (if l.info = l.cmd then 256 else 52) ≤ e.1.size at s
  change l.info.toNat + 52 ≤ e.1.size
  split at s <;> omega

theorem conventional_map (h : l.Valid w env m) :
    Conventional l ⟨l.map,24*l.entries.length⟩ := by
  intro lo
  obtain ⟨e,he,k,b,s⟩ := h.spanLayout.2.2 ⟨l.map,24*l.entries.length⟩
    (.tail _ (.head _)) lo
  refine ⟨e,he,k,b,?_⟩
  simpa only [ite_eq_right (map_ne_cmd h)] using s

theorem conventional_cmd (h : l.Valid w env m) : Conventional l ⟨l.cmd,256⟩ := by
  intro lo
  obtain ⟨e,he,k,b,s⟩ := h.spanLayout.2.2 ⟨l.cmd,l.command.size+1⟩
    (.tail _ (.tail _ (.head _))) lo
  exact ⟨e,he,k,b,by simpa using s⟩

theorem conventional_mods (h : l.Valid w env m) :
    Conventional l ⟨l.mods,16*l.sources.length⟩ := by
  intro lo
  obtain ⟨e,he,k,b,s⟩ := h.spanLayout.2.2 ⟨l.mods,16*l.sources.length⟩
    (.tail _ (.tail _ (.tail _ (.head _)))) lo
  refine ⟨e,he,k,b,?_⟩
  change l.mods.toNat + (if l.mods = l.cmd then 256 else 16*l.sources.length) ≤ e.1.size at s
  change l.mods.toNat + 16*l.sources.length ≤ e.1.size
  have := count h
  split at s <;> omega

theorem metadata_covered (h : l.Valid w env m) (safe : SafeSpan r) (conv : Conventional l r) :
    Covered l r := by
  by_cases lo : r.base.toNat < 0x100000
  · obtain ⟨e,he,k,b,s⟩ := conv lo
    exact ⟨e,he,k,by rw [b]; exact Nat.zero_le _,Nat.le_trans s (Nat.le_add_left _ _)⟩
  obtain ⟨e,he,k,b,s⟩ := low_covered h
  change e.1.base.toNat ≤ 0x100000 at b
  change 0x40000000 ≤ e.1.base.toNat + e.1.size at s
  exact ⟨e,he,k,Nat.le_trans b (Nat.le_of_not_lt lo),Nat.le_trans (safe_bound safe) s⟩

theorem ordered (h : l.Valid w env m) (left : l.entries[i]? = some e)
    (right : l.entries[j]? = some f) (lt : i < j) :
    e.1.base.toNat + e.1.size ≤ f.1.base.toNat := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp right
  exact h.memoryMap.2.2.1.rel_getElem_of_lt hi hj lt

theorem reserved_disjoint (h : l.Valid w env m) (atIndex : l.entries[i]? = some e)
    (kind : e.2 ≠ 1) (covered : Covered l r) : e.1.disjoint r := by
  obtain ⟨f,mem,k,lo,hi⟩ := covered
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
  have right := List.getElem?_eq_getElem hj
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact .inl (Nat.le_trans (ordered h atIndex right lt) lo)
  · subst j
    have eq := Option.some.inj (atIndex.symm.trans right)
    exact (kind (eq.symm ▸ k)).elim
  · exact .inr (Nat.le_trans hi (ordered h right atIndex gt))

theorem reserved (h : l.Valid w env m) (atIndex : l.entries[i]? = some e) (kind : e.2 ≠ 1) :
    (e.1.base.toNat > 0x3fffffff ∨ e.1.base.toNat + e.1.size ≤ 0x100000) ∧
    (e.1.base.toNat > 0x3fffffffff ∨ e.1.base.toNat + e.1.size < 0x100000001) ∧
    (e.1.base.toNat ≥ l.map.toNat + 24*l.entries.length ∨ e.1.base.toNat + e.1.size ≤ l.map.toNat) ∧
    (e.1.base.toNat ≥ l.info.toNat + 52 ∨ e.1.base.toNat + e.1.size ≤ l.info.toNat) := by
  have dis := fun {r : PhysRange} => reserved_disjoint (r := r) h atIndex kind
  have low := dis (low_covered h)
  have high := dis (high_covered h)
  change e.1.base.toNat + e.1.size ≤ 0x100000 ∨ 0x40000000 ≤ e.1.base.toNat at low
  change e.1.base.toNat + e.1.size ≤ 0x100000000 ∨ 0x4000000000 ≤ e.1.base.toNat at high
  exact ⟨by omega,by omega,
    Or.symm (dis (metadata_covered h (map_ok h).1 (conventional_map h))),
    Or.symm (dis (metadata_covered h (info_ok h).1 (conventional_info h)))⟩

theorem usable (h : l.Valid w env m) (atIndex : l.entries[i]? = some e) (kind : e.2 = 1) :
    (e.1.base.toNat > 0xa81fffff ∨ e.1.base.toNat + e.1.size < 0xa8000001) ∧
    (e.1.base.toNat > 0xea600fff ∨ e.1.base.toNat + e.1.size < 0xea600001) ∧
    (e.1.base.toNat > 0x22fffdffffff ∨ e.1.base.toNat + e.1.size < 0x22fffd000001) := by
  have dis := (h.memoryMap.2.1 i e atIndex).2.2.2.2.2.2 kind
  have bar := dis _ (.head _)
  have uart := dis _ (.tail _ (.tail _ (.head _)))
  have high := dis _ (.tail _ (.head _))
  change e.1.base.toNat + e.1.size ≤ 0xa8000000 ∨ 0xa8200000 ≤ e.1.base.toNat at bar
  change e.1.base.toNat + e.1.size ≤ 0xea600000 ∨ 0xea601000 ≤ e.1.base.toNat at uart
  change e.1.base.toNat + e.1.size ≤ 0x22fffd000000 ∨ 0x22fffe000000 ≤ e.1.base.toNat at high
  omega

end Kernel.Proofs.Direct.PrepMap
