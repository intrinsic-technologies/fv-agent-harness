import Kernel.Proofs.UserCopyCallerReplay
import Kernel.Proofs.UserCopyCallerBuffers
import Kernel.Proofs.UserCopyTrackBulk
import Kernel.Proofs.NicAdminMacWriteServiceFrame

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Proofs.Direct.CopyGuard
open Kernel.Proofs.Direct.SlotModel.SysTransition (PhysKeep PhysKeep0 phys_kstack phys0_kstack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

copyu_read SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.toCopy

variable {w : InitialWorld} {C : Prop} {i : Fin 16} {s ptr ret : Addr} {x : View}
  {n : Nat} {path : Bool}

theorem bufferUS {K : Addr → Prop} (away : ∀ p, K p → ¬ StackCopy.KStack p)
    (klow : ∀ p, K p → p.toNat < 2^32)
    (free : ∀ j, j < 4096 → ¬ K (PrepCopy.Pipe.buf + bump j))
    (hw : valid w) (Ci : C → i ≠ 0) (h : Input i s ret x)
    (start : StackCopy.SCertU n x (Ready x (s+80) ret ptr (copySite path))) :
    ∃ cost, HighCert.ATrackUS (CopyGuard.Entry i) w C K (fun _ => False) (HighCopy.PoolLog w) cost x
      (BufferPost x i s ret ptr path) := by
  obtain ⟨m,run⟩ := StackCopy.UserCopy.Bulk.copyInUS (P := CopyGuard.Entry i) hw x.ram i x.regs[2] (size x)
  refine ⟨n+(3+m),?_⟩
  refine HighCert.ATrackUS.bind (HighCert.ATrackUS.ofStack start away) ?_
  intro y r
  refine HighCert.ATrackUS.bind (HighCert.ATrackUS.ofStack
    (StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.toCopy
      r.pc r.held.sp h.area) away) ?_
  rintro u rfl
  have low := h.low r
  have bound := sizeBound x
  have arg : Direct.UserCopy.Bulk.user (!false) (atCopy path s y) = kbuf := by
    simp [Direct.UserCopy.Bulk.user,atCopy]
  have mark : CopyGuard.Entry i (atCopy path s y) := CopyGuard.Entry.write (h.request r) low arg bound
  have proof := HighCert.ATrackUS.journal_outside (J := HighCopy.PoolLog w)
    (run (C := C) (K := K) (D := fun _ => False) (q := kbuf) (h.request r)
      (fun _ _ => by rw [arg]; exact low.buffers _ false)
      (fun _ _ a v log => by
        simp only [Direct.UserCopy.Bulk.journal,Bool.false_eq_true,↓reduceIte] at log
        obtain ⟨j,hj,rfl,_⟩ := log
        exact .inl (low.area.byte j hj))
      Ci
      (fun _ j hj hit => by
        have hi := (UserState.slot_high (s := 0) hit).1
        change _ ≤ (PrepCopy.Pipe.buf + bump j).toNat at hi
        rw [PrepCopy.Pipe.buf_nat (show j < 4096 by omega)] at hi
        omega)
      away klow (fun j hj => free j (by omega)) (fun _ _ => low.offKey hw) mark)
  exact (HighCert.ATrackUS.keep proof).weaken fun _ q =>
    ⟨y,r,q.1,fun p hp => q.2 p (h.presentAt r p hp)⟩

theorem bufferPhysUS (hw : valid w) (Ci : C → i ≠ 0) (h : Input i s ret x)
    (start : StackCopy.SCertU n x (Ready x (s+80) ret ptr (copySite path))) :
    ∃ cost, HighCert.ATrackUS (CopyGuard.Entry i) w C PhysKeep (fun _ => False) (HighCopy.PoolLog w) cost x
      (BufferPost x i s ret ptr path) :=
  bufferUS phys_kstack (fun _ hp => by have := PhysKeep.bounds hp; omega)
    (fun _ hj => PhysKeep.not_buf hj) hw Ci h start

theorem bufferPhysUS0 (hw : valid w) (Ci : C → i ≠ 0) (h : Input i s ret x)
    (start : StackCopy.SCertU n x (Ready x (s+80) ret ptr (copySite path))) :
    ∃ cost, HighCert.ATrackUS (CopyGuard.Entry i) w C PhysKeep0 (fun _ => False) (HighCopy.PoolLog w) cost x
      (BufferPost x i s ret ptr path) :=
  bufferUS phys0_kstack (fun _ hp => by have := PhysKeep0.bounds hp; omega)
    (fun _ hj => PhysKeep0.not_buf hj) hw Ci h start

caller_track [
  Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.bufferP =>
    Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.bufferPhysUS,
  Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal0.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.bufferP =>
    Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.bufferPhysUS0
] in
  Kernel.Proofs.Direct.SlotModel.SysTransition.sys_writeS
  Kernel.Proofs.Direct.SlotModel.SysTransition.sys_writeS0

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
