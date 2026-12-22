import Kernel.Proofs.SymbolRegions
import X86Proofs.Refine.Field

namespace Kernel.Proofs.FieldRegions

open Prelude X86Proofs.Refine Kernel.Proofs.SymbolRegions

def Within (a b : MemoryRegion) : Prop :=
  b.start ≤ a.start ∧ a.start + a.size ≤ b.start + b.size

theorem Within.trans {a b c : MemoryRegion} (h : Within a b) (h' : Within b c) : Within a c := by
  simp only [Within] at *
  omega

theorem regionsWithin_of_within {R B : List MemoryRegion} {b : MemoryRegion} (hb : b ∈ B)
    (h : ∀ r ∈ R, Within r b) : RegionsWithin R B :=
  fun r hr => ⟨b, hb, h r hr⟩

structure ArrayLayout where
  base : Nat
  stride : Nat
  count : Nat
  deriving DecidableEq, Repr

namespace ArrayLayout

def region (A : ArrayLayout) : MemoryRegion :=
  ⟨A.base, A.stride * A.count⟩

def slot (A : ArrayLayout) (i : Nat) : MemoryRegion :=
  ⟨A.base + A.stride * i, A.stride⟩

def field (A : ArrayLayout) (i : Nat) (f : MemoryRegion) : MemoryRegion :=
  ⟨A.base + A.stride * i + f.start, f.size⟩

private theorem mul_add_le {s i j : Nat} (h : i < j) : s * i + s ≤ s * j := by
  have := Nat.mul_le_mul_left s (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at this
  exact this

theorem slot_within_region (A : ArrayLayout) {i : Nat} (hi : i < A.count) :
    Within (A.slot i) A.region := by
  have := mul_add_le (s := A.stride) hi
  simp only [Within, slot, region]
  omega

theorem field_within_slot (A : ArrayLayout) (i : Nat) {f : MemoryRegion}
    (hf : f.start + f.size ≤ A.stride) : Within (A.field i f) (A.slot i) := by
  simp only [Within, field, slot]
  omega

theorem field_mono (A : ArrayLayout) (i : Nat) {f g : MemoryRegion} (h : Within f g) :
    Within (A.field i f) (A.field i g) := by
  simp only [Within, field] at *
  omega

end ArrayLayout

namespace ProcField

def fds : MemoryRegion := ⟨776, 128⟩

def core : MemoryRegion := ⟨0, 776⟩

def fdsArray : ArrayLayout := ⟨776, 4, 32⟩

theorem fdsArray_region : fdsArray.region = fds := rfl

end ProcField

def procsArray : ArrayLayout := ⟨0x20d210, 912, 16⟩

theorem procsArray_region : procsArray.region = procsRegion := rfl

def procSlotRegion (i : Fin 16) : MemoryRegion := procsArray.slot i.val

def procFdsRegion (i : Fin 16) : MemoryRegion := procsArray.field i.val ProcField.fds

def procCoreRegion (i : Fin 16) : MemoryRegion := procsArray.field i.val ProcField.core

def procFdEntryRegion (i : Fin 16) (k : Fin 32) : MemoryRegion :=
  procsArray.field i.val (ProcField.fdsArray.slot k.val)

theorem procSlot_within_procs (i : Fin 16) : Within (procSlotRegion i) procsRegion :=
  procsArray_region ▸ procsArray.slot_within_region i.isLt

theorem procFds_within_procSlot (i : Fin 16) : Within (procFdsRegion i) (procSlotRegion i) :=
  procsArray.field_within_slot _ (by decide)

theorem procFds_within_procs (i : Fin 16) : Within (procFdsRegion i) procsRegion :=
  (procFds_within_procSlot i).trans (procSlot_within_procs i)

theorem procCore_within_procSlot (i : Fin 16) : Within (procCoreRegion i) (procSlotRegion i) :=
  procsArray.field_within_slot _ (by decide)

theorem procCore_within_procs (i : Fin 16) : Within (procCoreRegion i) procsRegion :=
  (procCore_within_procSlot i).trans (procSlot_within_procs i)

theorem procFdEntry_within_procFds (i : Fin 16) (k : Fin 32) :
    Within (procFdEntryRegion i k) (procFdsRegion i) :=
  procsArray.field_mono _ (ProcField.fdsArray_region ▸
    ProcField.fdsArray.slot_within_region k.isLt)

def ofilesArray : ArrayLayout := ⟨0x211d60, 24, 128⟩

theorem ofilesArray_region : ofilesArray.region = ofilesRegion := rfl

def ofileSlotRegion (i : Fin 128) : MemoryRegion := ofilesArray.slot i.val

theorem ofileSlot_within_ofiles (i : Fin 128) : Within (ofileSlotRegion i) ofilesRegion :=
  ofilesArray_region ▸ ofilesArray.slot_within_region i.isLt

def pipesArray : ArrayLayout := ⟨0x212960, 4120, 16⟩

def pipeSlotRegion (i : Fin 16) : MemoryRegion := pipesArray.slot i.val

namespace InodeField

def name : MemoryRegion := ⟨40, 64⟩

end InodeField

def procCoreSupport : List MemoryRegion := (List.finRange 16).map procCoreRegion

def procFdsSupport : List MemoryRegion := (List.finRange 16).map procFdsRegion

def fdInvFieldSupport : List MemoryRegion := procFdsSupport ++ fdRegions

theorem procCoreSupport_within_procs : RegionsWithin procCoreSupport procRegions :=
  regionsWithin_of_within (b := procsRegion) (by decide) fun r hr => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
    exact procCore_within_procs j

end Kernel.Proofs.FieldRegions
