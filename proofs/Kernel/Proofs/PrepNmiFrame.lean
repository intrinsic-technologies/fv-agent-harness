import Kernel.Proofs.PrepNmiBase
import Kernel.Proofs.LoaderSpanRelocate
import Kernel.Spec.GrubBoot.Preparation
import Kernel.Spec.Guarantees.NmiFrame

namespace Kernel.Proofs.Direct.PrepNmi

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.World Kernel.Spec.Statement
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def pushed (early : Bool) (b : Cpu) (m : Ram) : Ram :=
  let m := memStore m (slot early 32) (BitVec.zeroExtend 64 b.SS.selector)
  let m := memStore m (slot early 24) (regRsp b)
  let m := memStore m (slot early 16) (expectedNmiSavedRflags b)
  let m := memStore m (slot early 8) (BitVec.zeroExtend 64 b.CS.selector)
  memStore m (slot early 0) b.RIP

structure Saved (early : Bool) (b : Cpu) (m : Ram) : Prop where
  rip : WordAt m (slot early 0) b.RIP
  cs : WordAt m (slot early 8) (BitVec.zeroExtend 64 b.CS.selector)
  flags : WordAt m (slot early 16) (expectedNmiSavedRflags b)
  rsp : WordAt m (slot early 24) (regRsp b)
  ss : WordAt m (slot early 32) (BitVec.zeroExtend 64 b.SS.selector)

variable {early : Bool} {s : Cpu} {m : Ram} {a v : Addr}

theorem top_bounds (early : Bool) : 0x1209000 ≤ top early ∧ top early ≤ 0x1240000 := by
  cases early <;> decide

theorem slot_nat (early : Bool) {i : Nat} (h : i ≤ 40) :
    (slot early i).toNat = top early - 40 + i := by
  have := top_bounds early
  exact addr_nat (by omega)

theorem slot_low (early : Bool) {i : Nat} (h : i ≤ 32) :
    0x100000 ≤ (slot early i).toNat ∧ (slot early i).toNat + 8 ≤ 2^30 := by
  have := top_bounds early
  rw [slot_nat early (by omega)]
  omega

theorem slot_in (early : Bool) {i : Nat} (h : i ≤ 32) :
    top early - 40 ≤ (slot early i).toNat ∧ (slot early i).toNat + 8 ≤ top early := by
  have := top_bounds early
  rw [slot_nat early (by omega)]
  omega

private theorem store_word (m : Ram) (a x : Addr) : WordAt (memStore m a x) a x :=
  memStore_getElem?_self m a x (by decide)

private theorem below (m : Ram) (a x : Addr) ⦃p v : Addr⦄
    (prev : WordAt m p v) (bounds : a.toNat + 8 ≤ p.toNat ∧ p.toNat + 8 ≤ 2^64) :
    WordAt (memStore m a x) p v := by
  have hf : Frame (fun q => p.toNat ≤ q.toNat) m (memStore m a x) :=
    LoaderSpan.store_frame _ _ _ ⟨by omega,fun _ h => .inr (Nat.le_trans bounds.1 h)⟩
  apply prev.frame hf
  intro i hi
  rw [addr_sum _ _ (by omega)]
  omega

theorem saved (early : Bool) (b : Cpu) (m : Ram) : Saved early b (pushed early b m) := by
  let m₁ := memStore m (slot early 32) (BitVec.zeroExtend 64 b.SS.selector)
  let m₂ := memStore m₁ (slot early 24) (regRsp b)
  let m₃ := memStore m₂ (slot early 16) (expectedNmiSavedRflags b)
  let m₄ := memStore m₃ (slot early 8) (BitVec.zeroExtend 64 b.CS.selector)
  have ss := store_word m (slot early 32) (BitVec.zeroExtend 64 b.SS.selector)
  have rsp := store_word m₁ (slot early 24) (regRsp b)
  have flags := store_word m₂ (slot early 16) (expectedNmiSavedRflags b)
  have cs := store_word m₃ (slot early 8) (BitVec.zeroExtend 64 b.CS.selector)
  have sp := below m₁ (slot early 24) (regRsp b)
  have fl := below m₂ (slot early 16) (expectedNmiSavedRflags b)
  have code := below m₃ (slot early 8) (BitVec.zeroExtend 64 b.CS.selector)
  have pc := below m₄ (slot early 0) b.RIP
  have disj {i j : Nat} (h : i+8 ≤ j ∧ j ≤ 32) :
      (slot early i).toNat + 8 ≤ (slot early j).toNat ∧ (slot early j).toNat + 8 ≤ 2^64 := by
    rw [slot_nat early (by omega),slot_nat early (by omega)]
    have := top_bounds early
    omega
  exact ⟨store_word m₄ (slot early 0) b.RIP,pc cs (disj (by decide)),
    pc (code flags (disj (by decide))) (disj (by decide)),
    pc (code (fl rsp (disj (by decide))) (disj (by decide))) (disj (by decide)),
    pc (code (fl (sp ss (disj (by decide))) (disj (by decide))) (disj (by decide))) (disj (by decide))⟩

theorem slot_frame (m : Ram) (a x : Addr)
    (bounds : top early - 40 ≤ a.toNat ∧ a.toNat + 8 ≤ top early) :
    Frame (fun p => ¬ Scratch early p) m (memStore m a x) := by
  have := top_bounds early
  apply LoaderSpan.store_frame
  refine ⟨by omega,?_⟩
  intro p hp
  unfold Scratch at hp
  omega

theorem frame (early : Bool) (b : Cpu) (m : Ram) :
    Frame (fun p => ¬ Scratch early p) m (pushed early b m) := by
  unfold pushed
  iterate 4 refine Frame.trans ?_ (slot_frame _ _ _ (slot_in early (by decide)))
  exact slot_frame _ _ _ (slot_in early (by decide))

theorem pages (early : Bool) (b : Cpu) (m : Ram) :
    Frame BootPT.area m (pushed early b m) := by
  apply (frame early b m).mono
  intro p hp hn
  have := hn.range
  unfold BootPT.area at hp
  omega

theorem Backed.store (h : Backed early m) (a x : Addr) : Backed early (memStore m a x) :=
  fun p hp => memStore_isSome m a x p (h _ hp)

theorem Backed.pushed (h : Backed early m) (b : Cpu) : Backed early (PrepNmi.pushed early b m) :=
  ((((h.store _ _).store _ _).store _ _).store _ _).store _ _

variable [Kernel.Proofs.NetworkConfig]

theorem safeFrame {w : InitialWorld} {l : GrubBoot.Loader} {orig : Ram}
    (h : GrubBoot.PrefixRamPreserved pin w l orig m) (early : Bool) (b : Cpu) :
    GrubBoot.PrefixRamPreserved pin w l orig (pushed early b m) := by
  constructor
  · intro p hd hs
    exact (frame early b m p fun hn => hd hn.declared).trans (h.1 p hd hs)
  · intro p hd hs
    change peek _ _ = _ ∨ peek _ _ = _
    rw [frame early b m p fun hn => hd hn.declared]
    exact h.2 p hd hs

end Kernel.Proofs.Direct.PrepNmi
