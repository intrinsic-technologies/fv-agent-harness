import Kernel.Proofs.PremiseMemory

noncomputable section

namespace Kernel.Proofs.Premise
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.GrubBoot
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private theorem map_words : ∀ j : Fin loader.entries.length,
    let e := loader.entries[j.val]
    let off := 24*j.val
    word4 (page 1) off = 20 ∧
    word8 (fun n => page 1 (off+4+n)) = e.1.base ∧
    (word8 (fun n => page 1 (off+12+n))).toNat = e.1.size ∧
    word4 (page 1) (off+20) = e.2 := by
  decide

private theorem source_words : ∀ j : Fin 4,
    let source := base (j.val+4)
    let data := (Loader.modules world)[j.val]'j.isLt
    loader.sources[j.val]? = some source ∧ 0x100000 ≤ source.toNat ∧
    (word4 (page 3) (16*j.val)).toNat = source.toNat ∧
    (word4 (page 3) (16*j.val+4)).toNat = source.toNat + data.size ∧
    data.size ≤ 4096 ∧
    PhysRange.disjoint ⟨0x900000,world.elfService.size⟩ ⟨source,data.size⟩ ∧
    PhysRange.disjoint ⟨0xb00000,world.elfTools.size⟩ ⟨source,data.size⟩ ∧
    Kernel.Spec.Statement.bootScratch.disjoint ⟨source,data.size⟩ := by
  unfold PhysRange.disjoint
  decide

private theorem shift (k i n : Nat) :
    base k + BitVec.ofNat 64 i + BitVec.ofNat 64 n = base k + BitVec.ofNat 64 (i+n) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem loader_valid {m : Ram} (h : Present m) : loader.Valid world env m := by
  constructor
  · have word := fun i hi => h.dword (k := 0) (i := i) (by decide) hi
    exact ⟨by decide, by decide,
      congrArg (fun v : UInt32 => v &&& 0x4c) (word 0 (by decide)),
      congrArg UInt32.toNat (word 16 (by decide)), congrArg UInt32.toNat (word 20 (by decide)),
      congrArg UInt32.toNat (word 24 (by decide)), congrArg UInt32.toNat (word 44 (by decide)),
      congrArg UInt32.toNat (word 48 (by decide))⟩
  · obtain ⟨fits, good, order, cover⟩ := c6iMetalE820_accepted
    refine ⟨fits, ?_, order, cover⟩
    intro i e hi
    have valid := good e (List.mem_of_getElem? hi)
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨size,address,length,kind⟩ := map_words ⟨i,lt⟩
    change i < 22 at lt
    dsimp only
    refine ⟨(h.dword (k := 1) (i := 24*i) (by decide) (by omega)).trans size,
      ?_, ?_, ?_, valid⟩
    · rw [show loader.map + BitVec.ofNat 64 (24*i) + 4 = _ from shift 1 (24*i) 4]
      exact (h.qword (k := 1) (i := 24*i+4) (by decide) (by omega)).trans address
    · rw [show loader.map + BitVec.ofNat 64 (24*i) + 12 = _ from shift 1 (24*i) 12]
      exact (congrArg BitVec.toNat (h.qword (k := 1) (i := 24*i+12) (by decide) (by omega))).trans length
    · rw [show loader.map + BitVec.ofNat 64 (24*i) + 20 = _ from shift 1 (24*i) 20]
      exact (h.dword (k := 1) (i := 24*i+20) (by decide) (by omega)).trans kind
  · refine ⟨by unfold SafeSpan; decide, by decide,
      ⟨ByteArray.empty, ByteArray.empty, ByteArray.empty, .inl rfl, .inl rfl,
        .inr ⟨rfl,rfl⟩, rfl⟩, ?_⟩
    exact h.bytes (k := 2) (data := loader.command.push 0) (by decide) (by decide) rfl
  · refine ⟨rfl, ?_⟩
    intro i data hi
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hi
    change i < 4 at lt
    obtain ⟨source,lo,start,stop,fits,service,tools,stage⟩ := source_words ⟨i,lt⟩
    dsimp only
    refine ⟨base (i+4), source, lo, ?_, ?_, ?_, fun _ => service, fun _ => tools, stage⟩
    · exact (congrArg UInt32.toNat (h.dword (k := 3) (i := 16*i) (by decide) (by omega))).trans start
    · rw [show loader.mods + BitVec.ofNat 64 (16*i) + 4 = _ from shift 3 (16*i) 4]
      exact (congrArg UInt32.toNat (h.dword (k := 3) (i := 16*i+4) (by decide) (by omega))).trans stop
    · apply h.bytes (by omega) fits
      have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases cases with rfl | rfl | rfl | rfl <;> rfl
  · have span : ∀ r ∈ loader.spans world,
        0x100000 ≤ r.base.toNat ∧ r.base.toNat + r.size ≤ 0x200000 := by decide
    refine ⟨by unfold PhysRange.disjoint; decide, ?_, ?_⟩
    · intro r hr
      obtain ⟨lo,hi⟩ := span r hr
      exact ⟨⟨by omega, by omega, .inr (.inl ⟨lo,hi⟩)⟩, h.backed lo hi⟩
    · intro r hr low
      exact False.elim ((Nat.not_lt.mpr (span r (List.mem_of_mem_take hr)).1) low)

end Kernel.Proofs.Premise
