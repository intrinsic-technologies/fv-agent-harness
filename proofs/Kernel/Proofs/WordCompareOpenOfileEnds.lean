import Kernel.Proofs.FsRunEnds
import Kernel.Proofs.WordCompareOpenOfileEffects

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Ofile
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Linked ForkTables OpenArgs
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds)
open Kernel.Proofs.SymbolRegions
open Direct.FsRun (Ends contributes total total_keep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {x : View} {i : Nat} {r : Option Nat} {m : Ram} {k : Fin 128}

theorem Effects.apart (h : Effects x i r m) (hi : i < 256) {lo len : Nat}
    (bound : lo + len ≤ 0x222ae0)
    (miss : ∀ j, r = some j → lo + len ≤ 0x211d60 + 24*j ∨ 0x211d60 + 24*(j+1) ≤ lo) :
    ∀ w ∈ (⟨0x123fec0,8⟩ :: changes i r), lo + len ≤ w.start ∨ w.start+w.size ≤ lo := by
  intro w hw
  rcases List.mem_cons.mp hw with eq | inRow
  · subst w; dsimp only; omega
  cases r with
  | none => cases inRow
  | some j =>
    have := ofileAddr_nat j (h.selected j rfl).1
    have := inodeAddr_bounds hi
    have := miss j rfl
    simp only [changes,List.mem_cons,List.mem_nil_iff,or_false] at inRow
    rcases inRow with rfl | rfl <;> dsimp only <;> omega

theorem Effects.slots (h : Effects x i r m) (hi : i < 256) (p : Fin 16) (fd : Fin 32) :
    slotNumber m p fd = slotNumber x.ram p fd := by
  unfold slotNumber
  apply field_frame (h.frame hi)
  · simp only [procsRegion]; omega
  · apply h.apart hi
    · simp only [procsRegion]; omega
    · intro j _
      left
      simp only [procsRegion]
      omega

theorem Effects.pipes (h : Effects x i r m) (hi : i < 256) (p : Fin 16) :
    pipeHeader m p = pipeHeader x.ram p := by
  dsimp only [pipeHeader]
  congr 1 <;> apply field_frame (h.frame hi)
  all_goals first
    | (simp only [pipesRegion]; omega)
    | (apply h.apart hi
       · simp only [pipesRegion]; omega
       · intro j eq
         have := (h.selected j eq).1
         right
         simp only [pipesRegion]
         omega)

theorem Effects.other (h : Effects x i r m) (hi : i < 256) (ne : r ≠ some k.val) :
    openFile m k = openFile x.ram k := by
  dsimp only [openFile]
  congr 1 <;> apply field_frame (h.frame hi)
  all_goals first
    | (simp only [ofilesRegion]; omega)
    | (apply h.apart hi
       · simp only [ofilesRegion]; omega
       · intro j eq
         have diff : j ≠ k.val := by rintro rfl; contradiction
         simp only [ofilesRegion]
         omega)

theorem addRefRow (hi : i < 256) (m : Ram) (k : Fin 128) :
    openFile (addRef m i) k = openFile m k := by
  have := inodeAddr_bounds hi
  have fr := addRefFrame hi m
  dsimp only [openFile]
  congr 1 <;> apply field_frame fr <;> simp [ofilesRegion] <;> omega

theorem Effects.row (h : Effects x i r m) (hi : i < 256) (eq : r = some k.val) :
    (openFile x.ram k).refs = 0 ∧
      openFile m k = ⟨1,(args x).kind.toNat,(args x).obj.toNat⟩ := by
  have free := (h.selected _ eq).2
  constructor
  · rw [openFile_eq]
    change (memLoad x.ram (fileField k 0) 32).toNat = 0
    rw [fileField,file_field_addr,show ofileAddr k.val + BitVec.ofNat 64 0 =
      ofileAddr k.val from BitVec.add_zero _,free]
    rfl
  · rw [h.exactRam,eq,finalRam,installed,addRefRow hi,openFile_init]

theorem Effects.ends (h : Effects x i r m) (hi : i < 256)
    (kind : x.regs[7] = 1 ∨ x.regs[7] = 2) (ends : Ends x.ram) : Ends m := by
  have counts (p : Fin 16) (tag : Nat) (ht : tag = 3 ∨ tag = 4) :
      total m p tag = total x.ram p tag := by
    apply total_keep
    intro j
    by_cases eq : r = some j.val
    · obtain ⟨zero,row⟩ := h.row hi eq
      have ne : (args x).kind.toNat ≠ tag := by
        rcases kind with f | f <;> rcases ht with rfl | rfl <;> simp [args,f]
      simp [contributes,zero,row,ne]
    · rw [contributes,contributes,h.other hi eq]
  refine ⟨fun p => ?_,fun p => ?_,fun p => ?_⟩
  · rw [h.pipes hi,ends.readers,counts p 3 (.inl rfl)]
  · rw [h.pipes hi,ends.writers,counts p 4 (.inr rfl)]
  · rw [h.pipes hi,ends.used,counts p 3 (.inl rfl),counts p 4 (.inr rfl)]

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Ofile
