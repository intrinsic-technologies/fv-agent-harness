import Kernel.Proofs.LoaderSpanMemory
import Kernel.Proofs.Loader
import Kernel.Proofs.World

noncomputable section

namespace Kernel.Proofs.Direct.LoaderSpan

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r t : PhysRange} {m : Ram} {l : Loader} {w : InitialWorld} {env : PlatformEnv}
variable {a p : Addr} {bytes : ByteArray} {i j : Nat}

def imageRegion : PhysRange :=
  ⟨c6iMetalLayout.kernelCode.base,
    KernelLinkMap.pinned.bssEndAddr.toNat - c6iMetalLayout.kernelCode.base.toNat⟩

theorem safe_bound (h : SafeSpan r) : r.base.toNat + r.size ≤ 0x40000000 := h.2.1

theorem safe_fits (h : SafeSpan r) : r.base.toNat + r.size ≤ 2^64 :=
  Nat.le_trans (safe_bound h) (by decide)

theorem safe_sub (h : SafeSpan r) (lo : r.base.toNat ≤ t.base.toNat)
    (hi : t.base.toNat + t.size ≤ r.base.toNat + r.size) : SafeSpan t := by
  unfold SafeSpan at *
  dsimp only at *
  omega

theorem safe_disjoint (h : SafeSpan r) :
    imageRegion.disjoint r ∧ c6iMetalLayout.bootTables.disjoint r ∧
    c6iMetalLayout.nicDma.disjoint r ∧ c6iMetalLayout.pageTables.disjoint r := by
  have endAddr : KernelLinkMap.pinned.bssEndAddr.toNat = 0x62b000 := rfl
  obtain ⟨_,_,zones⟩ := h
  change (0x62b000 ≤ r.base.toNat ∨ r.base.toNat + r.size ≤ 0x200000) ∧
    (0x1600000 ≤ r.base.toNat ∨ r.base.toNat + r.size ≤ 0x1200000) ∧
    (0x1a00000 ≤ r.base.toNat ∨ r.base.toNat + r.size ≤ 0x1600000) ∧
    (0x21a00000 ≤ r.base.toNat ∨ r.base.toNat + r.size ≤ 0x1a00000)
  omega

theorem not_shared (h : r.disjoint t) (hr : r.contains p) (ht : t.contains p) : False := by
  unfold PhysRange.disjoint at h
  unfold PhysRange.contains at hr ht
  omega

theorem safe_image (h : SafeSpan r) (hp : r.contains p) :
    ¬ (inText p ∨ inRO p ∨ inData p ∨ inBSS p) := by
  intro hit
  refine not_shared (safe_disjoint h).1 ?_ hp
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x62b000
  unfold inText inRO inData inBSS at hit
  omega

theorem separate_apart (h : r.disjoint t) (fits : r.base.toNat + r.size ≤ 2^64) :
    Apart t.contains r.base r.size := by
  refine ⟨fits, ?_⟩
  intro p hp
  unfold PhysRange.contains at hp
  unfold PhysRange.disjoint at h
  omega

theorem span_at (src : l.sources[i]? = some a) (file : (Loader.modules w)[i]? = some bytes) :
    (l.spans w)[4+i]? = some ⟨a,bytes.size⟩ := by
  unfold Loader.spans
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_cons,List.length_nil,show 4 + i - (0+1+1+1+1) = i by omega,
    List.getElem?_zipWith,src,file]

theorem separate (h : l.Valid w env m) (left : (l.spans w)[i]? = some r)
    (right : (l.spans w)[j]? = some t) (ne : i ≠ j) : r.disjoint t := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp right
  by_cases lt : i < j
  · exact h.spanLayout.1.rel_getElem_of_lt hi hj lt
  · exact Or.symm (h.spanLayout.1.rel_getElem_of_lt hj hi (by omega))

theorem span_ok (h : l.Valid w env m) (atIndex : (l.spans w)[i]? = some r) :
    SafeSpan r ∧ Backed m r :=
  h.spanLayout.2.1 _ (List.mem_of_getElem? atIndex)

theorem info_ok (h : l.Valid w env m) : SafeSpan ⟨l.info,52⟩ ∧ Backed m ⟨l.info,52⟩ :=
  span_ok (i := 0) h rfl

theorem map_ok (h : l.Valid w env m) :
    SafeSpan ⟨l.map,24*l.entries.length⟩ ∧ Backed m ⟨l.map,24*l.entries.length⟩ :=
  span_ok (i := 1) h rfl

theorem command_ok (h : l.Valid w env m) :
    SafeSpan ⟨l.cmd,256⟩ ∧ Backed m ⟨l.cmd,l.command.size+1⟩ :=
  ⟨h.commandLine.1, (span_ok (i := 2) (r := ⟨l.cmd,l.command.size+1⟩) h rfl).2⟩

theorem descriptors_ok (h : l.Valid w env m) :
    SafeSpan ⟨l.mods,16*l.sources.length⟩ ∧ Backed m ⟨l.mods,16*l.sources.length⟩ :=
  span_ok (i := 3) h rfl

def descriptor (l : Loader) (i : Nat) := l.mods + BitVec.ofNat 64 (16*i)

theorem descriptor_ok (h : l.Valid w env m) (hi : i < l.sources.length) :
    SafeSpan ⟨descriptor l i,16⟩ ∧ Backed m ⟨descriptor l i,16⟩ := by
  obtain ⟨safe, backed⟩ := descriptors_ok h
  have hi' : l.mods.toNat + 16*l.sources.length ≤ 2^64 := safe_fits safe
  have eq : (descriptor l i).toNat = l.mods.toNat + 16*i := addr_sum _ _ (by omega)
  refine ⟨safe_sub safe ?_ ?_, ?_⟩
  · change l.mods.toNat ≤ (descriptor l i).toNat
    omega
  · change (descriptor l i).toNat + 16 ≤ l.mods.toNat + 16*l.sources.length
    omega
  · intro p hp
    apply backed
    change (descriptor l i).toNat ≤ p.toNat ∧ p.toNat < (descriptor l i).toNat + 16 at hp
    change l.mods.toNat ≤ p.toNat ∧ p.toNat < l.mods.toNat + 16*l.sources.length
    omega

end Kernel.Proofs.Direct.LoaderSpan
