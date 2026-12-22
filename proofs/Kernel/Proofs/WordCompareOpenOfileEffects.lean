import Kernel.Proofs.WordCompareOpenOfileEntry
import Kernel.Proofs.WordCompareOpenOfileStores

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open.Ofile
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe ForkTables OpenArgs
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr inodeAddr_bounds fieldAddr_toNat inRegions_head RamfsInv)
open Direct.FsRecovery.Inode (saved_frame saved_high Stack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {x : View} {i j : Nat} {r : Option Nat} {m : Ram}

def value : Option Nat → Addr
  | none => -24
  | some j => bump j

def finalRam (x : View) (i : Nat) : Option Nat → Ram
  | none => push x
  | some j => installed (args x) (push x) i j

def changes (i : Nat) : Option Nat → List Prelude.MemoryRegion
  | none => []
  | some j => [⟨(ofileAddr j).toNat,24⟩,⟨(inodeAddr i).toNat+32,4⟩]

structure Effects (x : View) (i : Nat) (r : Option Nat) (m : Ram) : Prop where
  exactRam : m = finalRam x i r
  selected : ∀ j, r = some j → j < 128 ∧ memLoad x.ram (ofileAddr j) 32 = 0

theorem stack : Stack 0x123fec8 := by unfold Stack; decide

theorem addRefFrame (hi : i < 256) (m : Ram) :
    RamWriteFrame m (addRef m i) [⟨(inodeAddr i).toNat+32,4⟩] := by
  have := inodeAddr_bounds hi
  have ref : (inodeAddr i + 32).toNat = (inodeAddr i).toNat+32 :=
    fieldAddr_toNat hi (c := 32) (by decide)
  exact (RamWriteFrame.refl _ _).memStore _ (inRegions_head (by dsimp only; omega))

theorem Effects.writes (h : Effects x i r m) (hi : i < 256) :
    RamWriteFrame (push x) m (changes i r) := by
  rw [h.exactRam]
  cases r with
  | none => exact .refl _ _
  | some j =>
    have hj := (h.selected j rfl).1
    have num := ofileAddr_nat j hj
    have f := init_frame (fr := args x) (m := push x) (a := ofileAddr j) (by omega)
    exact f.trans_append (addRefFrame hi _)

theorem Effects.frame (h : Effects x i r m) (hi : i < 256) :
    RamWriteFrame x.ram m (⟨0x123fec0,8⟩ :: changes i r) :=
  (saved_frame stack x.ram x.regs[5]).trans_append (h.writes hi)

theorem Effects.stackWords (h : Effects x i r m) (hi : i < 256) :
    memLoad m 0x123fec0 64 = x.regs[5] ∧
    memLoad m 0x123fec8 64 = memLoad x.ram 0x123fec8 64 := by
  have small : ∀ w ∈ changes i r, w.start + w.size ≤ 0x629300 := by
    intro w hw
    cases r with
    | none => cases hw
    | some j =>
      have hj := (h.selected j rfl).1
      have := ofileAddr_nat j hj
      have := inodeAddr_bounds hi
      simp only [changes,List.mem_cons,List.mem_nil_iff,or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega
  have f := h.writes hi
  rw [f.load_above (a := 0x123fec0) (k := 64) small (by decide) (by decide),
      f.load_above (a := 0x123fec8) (k := 64) small (by decide) (by decide)]
  exact ⟨read_back _ _ _ (by decide) (by decide),read_past _ _ _ _ _ (by decide)⟩

theorem Effects.inv {words : Nat} (h : Effects x i r m) (hi : i < 256)
    (inv : RamfsInv words x.ram) : RamfsInv words m := by
  have saved : RamfsInv words (push x) :=
    inv.frame_high (saved_frame stack x.ram x.regs[5]) (saved_high stack)
  rw [h.exactRam]
  cases r with
  | none => exact saved
  | some j =>
    have num := ofileAddr_nat j (h.selected j rfl).1
    have hj := (h.selected j rfl).1
    have f := init_frame (fr := args x) (m := push x) (a := ofileAddr j) (by omega)
    have before := saved.frame_off f (by
      intro w hw
      obtain rfl := List.mem_singleton.mp hw
      dsimp only
      omega)
    have ref : (inodeAddr i + 32).toNat = (inodeAddr i).toNat+32 :=
      fieldAddr_toNat hi (c := 32) (by decide)
    exact before.store_hdr hi _ ref (by decide) (.inr (.inr (by decide)))

end Kernel.Proofs.Direct.SlotModel.FsRun.Open.Ofile
