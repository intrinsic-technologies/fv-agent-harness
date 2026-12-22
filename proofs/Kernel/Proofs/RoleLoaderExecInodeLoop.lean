import Kernel.Proofs.RoleLoaderExecInodeRound
import Kernel.Proofs.ProcRecoveryLoadCopyLoop
import Kernel.Proofs.RoleLoaderExecInodeSlot

namespace Kernel.Proofs.Direct.SlotModel
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
slot_rule ProcRecovery.Load.copyDone
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {s src info done len count : Addr} {n j : Nat}
  {x y z u x0 : View} {w : InitialWorld} {D : Addr → Prop} {m t q r : Ram}

theorem ITransfer.trans (a : ITransfer i s m t) (b : ITransfer i s t q) : ITransfer i s m q :=
  ⟨a.frame.trans b.frame,b.back⟩

theorem ITransfer.tables (h : Caller i s src info x) (a : ITransfer i s t q) :
    Frame UserState.Protected t q := by
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  have : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  refine a.frame.mono ?_
  intro p b
  unfold UserState.Protected BootPT.area Descriptors.Area at b
  unfold offInode data Window
  omega

theorem ITransfer.space (h : Caller i s src info x) (a : ITransfer i s t q) (b : Space i t) :
    Space i q := by
  refine ⟨b.layout.frame (a.frame.mono ?_),
    b.tree.frame ((a.tables h).mono (fun p hp => .inl (UserState.pages_area i p hp))),a.back⟩
  intro p hp
  have := h.low
  have : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  unfold layoutArea Window at hp
  unfold offInode data Window
  omega

structure ICopyExit (i : Fin 16) (s len : Addr) (y z : View) : Prop extends Cursor i s len z where
  pc : z.pc = 0x2064c3
  change : ITransfer i s y.ram z.ram

theorem CopyExit.toI (low : 192 ≤ s.toNat) (e : CopyExit i s len y z) : ICopyExit i s len y z := by
  refine ⟨e.toCursor,e.pc,⟨e.change.frame.mono ?_,e.change.back⟩⟩
  rintro p ⟨stack,cell⟩
  refine ⟨?_,cell⟩
  intro hw
  apply stack
  unfold Window at *
  omega

theorem IProgress.follow (a : IProgress i s count y z) (rest : ICopyExit i s len z u) :
    ICopyExit i s len y u := ⟨rest.toCursor,rest.pc,a.change.trans rest.change⟩

def copyChargeI (x0 : View) (n : Nat) (va len filesz off : Addr) : Nat → Addr → Nat
  | 0, _ => 3
  | k+1, done =>
    if done.toNat < len.toNat then
      fragmentCostI x0 n va len filesz off done +
        copyChargeI x0 n va len filesz off k (done + copyCount va len filesz done)
    else 3

def segmentCopyCostI (x0 : View) (n : Nat) (m : Ram) (j : Nat) :=
  copyChargeI x0 n (phVa m (phAt j)) (phMemsz m (phAt j)) (phFilesz m (phAt j))
    (phOff m (phAt j)) (phMemsz m (phAt j)).toNat 0

end Kernel.Proofs.Direct.ProcRecovery.Load
