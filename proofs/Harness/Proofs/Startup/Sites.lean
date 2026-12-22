import Harness.Proofs.Startup.Entry

set_option autoImplicit false
namespace JobChannel.Startup
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs Kernel.Spec.Elf

def Slice (img : ByteArray) (n : Nat) (raw : List UInt8) : Prop :=
  n + raw.length ≤ fileSize img ∧
    ∀ i : Fin raw.length, baByte img (offset img + (n + i.val)) = raw[i.val]

instance (img : ByteArray) (n : Nat) (raw : List UInt8) : Decidable (Slice img n raw) := by
  unfold Slice
  infer_instance

def pcAt (n : Nat) := entry + BitVec.ofNat 64 n

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

theorem slice_code {img : ByteArray} {n : Nat} {raw : List UInt8} {s : X86.State σ}
    (ok : EntryImage img) (mapped : Mapped img s) (actual : Slice img n raw) :
    CodeIn (codeRange (pcAt n) raw) s := by
  intro x hx
  obtain ⟨i,rfl⟩ := (mem_codeRange_iff ..).mp hx
  obtain ⟨_,_,_,_,atBase,_⟩ := ok
  obtain ⟨bound,content⟩ := actual
  have code := mapped (n + i.val) (by omega)
  rw [atBase,content i] at code
  change (entry + BitVec.ofNat 64 (n + i.val)).toNat < memoryLimit σ ∧
    MemoryLayout.CodeByte s.external (entry + BitVec.ofNat 64 (n + i.val)) raw[i.val] at code
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at code
  exact code

def ImageStep (n : Nat) (raw : List UInt8) (pre : X86.State σ → Prop)
    (eff : X86.State σ → Effect) : Prop :=
  ∀ (img : ByteArray) (s : X86.State σ), EntryImage img → Mapped img s → Slice img n raw →
    ReadyToStep s → pre s → ∃ t, stepTo s t ∧ ReadyToStep t ∧ (eff s).Holds s t

theorem certify (n : Nat) (raw : List UInt8) {pre : X86.State σ → Prop}
    {eff : X86.State σ → Effect}
    (h : StepEffect pre (codeRange (pcAt n) raw) eff) :
    ImageStep n raw pre eff := by
  intro img s ok mapped actual ready p
  exact h s ready (slice_code ok mapped actual) p

structure Site (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] where
  start : Nat
  raw : List UInt8
  pre : X86.State σ → Prop
  eff : X86.State σ → Effect
  runs : ImageStep start raw pre eff

def checked (n : Nat) (raw : List UInt8) {pre : X86.State σ → Prop}
    {eff : X86.State σ → Effect}
    (h : StepEffect pre (codeRange (pcAt n) raw) eff) : Site σ :=
  ⟨n,raw,pre,eff,certify n raw h⟩

end JobChannel.Startup
