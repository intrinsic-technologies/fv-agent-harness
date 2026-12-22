import Kernel.Proofs.NanoTimeFault
import Kernel.Proofs.UserStateRegion
import Kernel.Proofs.NanoTimeRequest

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {u : Fin 16} {s ret tick : Addr} {x y z : View} {m n : Ram}

def Written (u : Fin 16) (x : View) (tick : Addr) (m : Ram) :=
  ∀ k, k < 16 → ∃ p, userByteAddress m u ((destination x).toNat+k) true p ∧
    peek m p = some (fieldByte x tick k)

def copyFrame (s : Addr) (u : Fin 16) (p : Addr) :=
  ¬ Window (s-88).toNat 88 p ∧ ¬ (c6iMetalLayout.slotRange u).contains p

theorem copyFrame.input
    (fr : Frame (copyFrame s u) m n) :
    Frame (fun p => Inputs p ∧ ¬ Window (s-88).toNat 88 p) m n := by
  apply fr.mono
  rintro p ⟨inp,hp⟩
  refine ⟨hp,fun slot => ?_⟩
  have low := (UserState.slot_high slot).1
  unfold Inputs InitialArg Direct.Workspace inData BootPT.area inBSS ModuleInput at inp
  omega

theorem copyFrame.tables (stack : Direct.NanoTime.Sys.Stack s)
    (fr : Frame (copyFrame s u) m n) : Frame BootPT.area m n := by
  apply (copyFrame.input fr).mono
  intro p hp
  refine ⟨Direct.Inputs.tables hp,?_⟩
  have := stack.minus88
  have := stack.hi
  unfold BootPT.area at hp
  unfold Window
  omega

theorem copyFrame.other (stack : Direct.NanoTime.Sys.Stack s)
    (fr : Frame (copyFrame s u) m n) (v : Fin 16) (ne : v ≠ u) :
    Frame (c6iMetalLayout.slotRange v).contains m n := by
  apply fr.mono
  intro p hp
  change (c6iMetalLayout.slotRange v).contains p at hp
  have := stack.minus88
  have := stack.hi
  have := (UserState.slot_high hp).1
  refine ⟨by unfold Window; omega,fun other => ?_⟩
  have disjoint := c6iMetalLayout_valid.slotsPairwiseDisjoint v u ne
  unfold PhysRange.contains at hp other
  unfold PhysRange.disjoint at disjoint
  omega

theorem Request.written (r : Request u s ret x tick z) (fr : Frame (copyFrame s u) z.ram m)
    (bytes : ∀ k, k < 16 → ∃ p, userByteAddress z.ram u ((destination x).toNat+k) true p ∧
      peek m p = peek z.ram (s+16+bump k)) :
    Written u x tick m := by
  intro k hk
  obtain ⟨p,addr,byte⟩ := bytes k hk
  refine ⟨p,?_,byte.trans (r.buffer.2.1 k hk)⟩
  have tables := copyFrame.tables r.stack fr
  have pages : Frame (c6iMetalLayout.slotTables u).contains z.ram m :=
    tables.mono fun _ hp => (UserState.PageReads.slot hp).1
  have walk : walkUserVa m (c6iMetalLayout.slotPml4 u) ((destination x).toNat+k) =
      walkUserVa z.ram (c6iMetalLayout.slotPml4 u) ((destination x).toNat+k) :=
    (r.image.slots u).holds.walk_frame pages _ _ _ _
  unfold userByteAddress
  rw [walk]
  exact addr

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
