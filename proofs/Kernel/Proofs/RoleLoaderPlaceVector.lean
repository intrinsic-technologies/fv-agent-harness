import Kernel.Proofs.RoleLoaderPlaceName
import Kernel.Proofs.RoleLoaderVector

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open UserCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def VectorWords (m : Ram) :=
  memLoad m 0x211c20 64 = 1 ∧ memLoad m 0x211c28 64 = 0x103fefff0 ∧
  memLoad m 0x211c30 64 = 0 ∧ memLoad m 0x211c38 64 = 0 ∧
  memLoad m 0x211c40 64 = 0 ∧ memLoad m 0x211c48 64 = 0

structure VectorPlaced (w : InitialWorld) (r : Role) (x z : View) : Prop where
  pc : z.pc = 0x20195e
  ok : z.regs[0] = 0
  regs : StackRegs r.slot 0x123fef0 z
  state : StackState w r x z.ram
  top : memLoad z.ram 0x123ff10 64 = 0x103feffc0
  vector : ∃ m, VectorWords m ∧ Frame (SlotInit.pages r.slot) m z.ram ∧
    Bulk.Bytes true m z.ram r.slot 0x103feffc0 0x211c20 48

variable {w : InitialWorld} {r : Role} {x y z t : View} {m : Ram}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem vec_frame (m : Ram) : Frame (fun p => ¬ StackScratch p) m (vecRam m) := by
  unfold vecRam vecPush vecZeros vecArgv
  iterate 8
    refine Frame.afterWrite _ _ _ ?_ (by decide) ?_
    case refine_2 => simp [StackScratch,Window]; intros; omega
  exact Frame.refl _

omit [Kernel.Proofs.NetworkConfig] in
theorem vec_words (m : Ram) : VectorWords (vecRam m) := by
  unfold VectorWords vecRam vecPush vecZeros vecArgv
  simp (disch := decide +kernel) only [read_past,read_back,and_self]
  decide

omit [Kernel.Proofs.NetworkConfig] in
theorem vec_top (m : Ram) : memLoad (vecRam m) 0x123ff10 64 = 0x103feffc0 := by
  unfold vecRam vecPush
  rw [read_past _ _ _ _ _ (by decide)]
  exact word64_at _ _ _

theorem vector_placed (a : CopiedBuffer w r x 0x103feffc0 0x211c20 48 0x20195e y z)
    (mem : y.ram = vecRam m) : VectorPlaced w r x z := by
  refine ⟨a.copy.pc,a.copy.result,a.regs,a.state,?_,
    ⟨y.ram,mem.symm ▸ vec_words m,(copy_kept a.copy).mono (fun _ => StackKeep.pages _),
      a.copy.bytes⟩⟩
  have keep : Inside (fun p => ¬ Bulk.scratch 0x123feb0 p ∧
      ¬ Bulk.dest true r.slot 0x211c20 48 p) 0x123ff10 8 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    refine ⟨?_,?_⟩
    · change ¬ Window 0x123fea0 88 p
      unfold Window
      omega
    · intro hit
      have := UserState.slot_high (s := r.slot) hit
      omega
  exact (a.copy.frame.load (a := 0x123ff10) (n := 64) keep).trans (by rw [mem]; exact vec_top _)

end Kernel.Proofs.Direct.RoleLoader
