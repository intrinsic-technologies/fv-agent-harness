import Kernel.Proofs.SlotClearLoop
import Kernel.Proofs.SlotSupervisor
import Kernel.Proofs.SlotMap
import Kernel.Proofs.TableFrameSlots

namespace Kernel.Proofs.Direct.SlotInit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

open SlotMap
abbrev Image := Nat → Fin 512 → Addr

def put (f : Image) (p : Nat) (i : Fin 512) (v : Addr) : Image :=
  fun q j => if q = p ∧ j = i then v else f q j

def blank : Image := fun _ _ => 0

def shared (i : Fin 512) : Addr :=
  if i.val = 0 then 0x1a04023 else if i.val = 2 then 0x1a06023 else 0x1a07023

def Contents (s : Fin 16) (m : Ram) (f : Image) :=
  ∀ p, p < 67 → ∀ i, WordAt m (cell s p i) (f p i)

def Installed (s : Fin 16) (m : Ram) := Contents s m (initialWord s 0x1a02023 shared)

structure Source (m : Ram) : Prop where
  base : WordAt m 0x20d010 0x1a00000
  slot : ∀ i : Fin 16, WordAt m (0x20d120 + BitVec.ofNat 64 (8*i.val)) (c6iMetalLayout.slotPml4 i)
  hi : WordAt m 0x1a00800 0x1a02023
  dir : WordAt m 0x1a01000 0x1a04023
  nic : WordAt m 0x1a01010 0x1a06023
  uart : WordAt m 0x1a01018 0x1a07023

def stable (p : Addr) :=
  (0x20d000 ≤ p.toNat ∧ p.toNat < 0x20d210) ∨
  (0x1a00000 ≤ p.toNat ∧ p.toNat < 0x1a01020)

variable {s : Fin 16} {m n : Ram} {f : Image} {p : Nat} {i : Fin 512}

theorem Source.frame (src : Source m) (hf : Frame stable m n) : Source n := by
  have small {a x : Addr} (h : WordAt m a x)
      (inRange : (0x20d000 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x20d210) ∨
      (0x1a00000 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x1a01020)) : WordAt n a x := by
    refine h.frame hf fun t ht => ?_
    unfold stable
    rw [addr_sum _ _ (by omega)]
    omega
  refine ⟨small src.base (by decide),fun j => small (src.slot j) ?_,small src.hi (by decide),
    small src.dir (by decide),small src.nic (by decide),small src.uart (by decide)⟩
  left
  rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  simp only [BitVec.reduceToNat]
  omega

theorem pages.bounds {a : Addr} (h : pages s a) :
    (c6iMetalLayout.slotTables s).contains a := by
  unfold pages Window at h
  change (c6iMetalLayout.slotPml4 s).toNat ≤ _ ∧
    _ < (c6iMetalLayout.slotPml4 s).toNat + 0x48000
  omega

theorem cell_inside (s : Fin 16) {p} (hp : p < 67) (i : Fin 512) :
    Inside (pages s) (cell s p i) 8 := by
  obtain ⟨eq,hi⟩ := cell_geometry s hp i
  have lo := (BootPT.slot_bounds s).1
  exact ⟨by omega,by omega,fun r x y => by unfold pages Window; omega⟩

theorem cell_valid (s : Fin 16) {p} (hp : p < 67) (i : Fin 512) :
    Inside Workspace (cell s p i) 8 :=
  (workspace s p hp).sub _ _ (by omega)

theorem Contents.frame (h : Contents s m f) (hf : Frame (pages s) m n) : Contents s n f :=
  fun p hp i => (h p hp i).frame hf (cell_inside s hp i).byte

theorem Installed.frame (h : Installed s m) (hf : Frame (pages s) m n) : Installed s n :=
  Contents.frame h hf

theorem Contents.write (h : Contents s m f) (hp : p < 67) (i : Fin 512) (v : Addr) :
    Contents s (memStore m (cell s p i) v) (put f p i v) := by
  intro q hq j
  unfold put
  split
  · rename_i eq
    obtain ⟨rfl,rfl⟩ := eq
    exact WordAt.write _ _ _
  · rename_i diff
    apply (h q hq j).past
    obtain ⟨eq,hi⟩ := cell_geometry s hp i
    obtain ⟨eq',hi'⟩ := cell_geometry s hq j
    unfold Separate
    omega

theorem store_frame (m : Ram) (s : Fin 16) {p} (hp : p < 67) (i : Fin 512) (v : Addr) :
    Frame (fun a => ¬ pages s a) m (memStore m (cell s p i) v) :=
  BootPT.store_frame _ _ _ ((cell_inside s hp i).apart fun _ h => h)

theorem stable_off (s : Fin 16) (a : Addr) (h : stable a) : ¬ pages s a := by
  have lo := (BootPT.slot_bounds s).1
  unfold stable at h
  unfold pages Window
  omega

theorem cell_0 (s : Fin 16) (p : Nat) : cell s p 0 = table s p := by simp [cell]

theorem table_next (s : Fin 16) (p : Nat) :
    table s p + 4096#64 = table s (p+1) := by
  unfold table
  rw [Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]

end Kernel.Proofs.Direct.SlotInit
