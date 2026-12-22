import Kernel.Proofs.WordCompareOpenPublishTables
import Kernel.Proofs.FsRecoveryForkTables
import Kernel.Proofs.WordCompareOpenPublished

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Linked ForkTables
open Kernel.Proofs.SymbolRegions
open Direct.FsRun (Balanced points linked_slot slot_read)
open Direct.FsRecovery (descriptor_nat file_refs)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

local notation "lm" => KernelLinkMap.pinned
variable {p : Fin 16} {d : Fin 32} {j : Fin 128} {m n t : Ram} {x : View} {i : Nat}

structure Pending (m n : Ram) (j : Fin 128) : Prop where
  slots : ∀ p d, slotNumber n p d = slotNumber m p d
  refs : ∀ k : Fin 128, (openFile n k).refs =
    (openFile m k).refs + if j = k then 1 else 0

theorem Ofile.Effects.pending (h : Ofile.Effects x i (some j.val) n) (hi : i < 256) :
    Pending x.ram n j := by
  refine ⟨h.slots hi,?_⟩
  intro k
  by_cases eq : j = k
  · subst k
    obtain ⟨free,row⟩ := h.row (k := j) hi rfl
    rw [row,free,ite_eq_left rfl]
  · have ne : some j.val ≠ some k.val := fun e => eq (Fin.ext (Option.some.inj e))
    rw [h.other hi ne,ite_eq_right eq,Nat.add_zero]

theorem Pending.high {ws : List Prelude.MemoryRegion} (h : Pending m n j)
    (f : RamWriteFrame n t ws) (off : ∀ w ∈ ws, 0x222ae0 ≤ w.start) :
    Pending m t j := by
  constructor
  · intro a b
    rw [← h.slots a b,slotNumber_eq,slotNumber_eq,linked_slot,Direct.FsRun.lm]
    have := descriptor_nat a b
    rw [f.load_below (by decide) off (by omega)]
  · intro k
    rw [← h.refs k]
    change fieldNat t ofilesRegion (24*k.val+0) 32 = fieldNat n ofilesRegion (24*k.val+0) 32
    apply field_frame f
    · simp only [ofilesRegion]; omega
    · intro w hw
      have := off w hw
      left
      simp only [ofilesRegion]
      omega

namespace Publish

theorem slotRead (m : Ram) (p : Fin 16) (d : Fin 32) (j : Fin 128) (flags : Addr) :
    slotNumber (update m p d j flags) p d = j.val + 1 := by
  have := descriptor_nat p d
  have plus : (fdAddr lm p d + 2).toNat = (fdAddr lm p d).toNat + 2 :=
    addr_sum _ 2 (by omega)
  rw [slotNumber_eq,linked_slot,Direct.FsRun.lm,update]
  rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
  rw [read_back _ _ _ (by decide) (by decide),number_nat]

theorem other (m : Ram) (p : Fin 16) (d : Fin 32) (j : Fin 128) (flags : Addr)
    (a : Fin 16) (b : Fin 32) (ne : a ≠ p ∨ b ≠ d) :
    slotNumber (update m p d j flags) a b = slotNumber m a b := by
  have sep : a.val ≠ p.val ∨ b.val ≠ d.val := by
    rcases ne with h | h
    · exact .inl (fun e => h (Fin.ext e))
    · exact .inr (fun e => h (Fin.ext e))
  have := descriptor_nat p d
  have := descriptor_nat a b
  rw [slotNumber_eq,slotNumber_eq,linked_slot,Direct.FsRun.lm]
  apply congrArg BitVec.toNat
  apply (frame m p d j flags).memLoad_eq
  simp only [writes,outside_cons,outside_nil]
  omega

theorem refs (m : Ram) (p : Fin 16) (d : Fin 32) (j : Fin 128) (flags : Addr) (k : Fin 128) :
    (openFile (update m p d j flags) k).refs = (openFile m k).refs := by
  change fieldNat (update m p d j flags) ofilesRegion (24*k.val+0) 32 =
    fieldNat m ofilesRegion (24*k.val+0) 32
  apply field_frame (frame m p d j flags)
  · simp only [ofilesRegion]; omega
  · intro w hw
    right
    have := low p d w hw
    simp only [ofilesRegion]
    omega

theorem balanced (before : Balanced m) (h : Pending m n j)
    (free : slotNumber m p d = 0) (flags : Addr) : Balanced (update n p d j flags) := by
  apply before.replace p d
  · intro a b ne
    apply UInt16.toNat_inj.mp
    rw [← slot_read,← slot_read,other n p d j flags a b ne,h.slots]
  · intro k
    rw [← file_refs,← file_refs,refs,h.refs]
    unfold points
    rw [← slot_read,← slot_read,free,slotRead]
    by_cases eq : j = k
    · subst k
      simp
    · have ne : j.val ≠ k.val := fun e => eq (Fin.ext e)
      simp [eq,ne]

end Publish
end Kernel.Proofs.Direct.SlotModel.FsRun.Open
