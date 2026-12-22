import Kernel.Proofs.SysTransitionPhysKeepServiceFrame
import Kernel.Proofs.NicAdminMacWriteRxCheck

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
open Kernel.Proofs.Direct.SlotModel.SysTransition (PhysKeep0 phys0_kstack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {C : Prop} {i : Fin 16} {s ptr ret : Addr} {x : View}
  {n : Nat} {path : Bool}

theorem _root_.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal0.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.bufferP
    (hw : valid w) (Ci : C → i ≠ 0) (h : Input i s ret x)
    (start : StackCopy.SCert n x (Ready x (s+80) ret ptr (copySite path))) :
    ∃ cost, HighCert.ATrackTP w C PhysKeep0 (fun _ => False) (HighCopy.PoolLog w) cost x
      (BufferPost x i s ret ptr path) := by
  obtain ⟨m,run⟩ := StackCopy.UserCopy.Bulk.copyTameP hw x.ram false i x.regs[2] (size x)
  refine ⟨n+(3+m),?_⟩
  refine HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack start phys0_kstack) ?_
  intro y r
  refine HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.toCopy r.pc r.held.sp h.area)
    phys0_kstack) ?_
  rintro u rfl
  have low := h.low r
  have bound := sizeBound x
  have arg : Direct.UserCopy.Bulk.user (!false) (atCopy path s y) = kbuf := by
    simp [Direct.UserCopy.Bulk.user,atCopy]
  have proof := HighCert.ATrackTP.journal_outside (J := HighCopy.PoolLog w)
    (run (C := C) (K := PhysKeep0) (D := fun _ => False) (q := kbuf) (h.request r)
      (fun _ _ => by rw [arg]; exact low.buffers _ false)
      (fun _ _ a v log => by
        simp only [Direct.UserCopy.Bulk.journal,Bool.false_eq_true,↓reduceIte] at log
        obtain ⟨j,hj,rfl,_⟩ := log
        exact .inl (low.area.byte j hj))
      Ci
      (fun _ j hj => SysTransition.low_private (by
        change (PrepCopy.Pipe.buf + bump j).toNat < 2^30
        rw [PrepCopy.Pipe.buf_nat (show j < 4096 by omega)]
        omega))
      phys0_kstack (fun p hp => by have := PhysKeep0.bounds hp; omega)
      (fun j hj => SysTransition.PhysKeep0.not_buf (show j < 4096 by omega))
      (fun _ _ => low.offKey hw))
  exact (HighCert.ATrackTP.keep proof).weaken fun _ q =>
    ⟨y,r,q.1,fun p hp => q.2 p (h.presentAt r p hp)⟩

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
keep0_read PrepCopy.Pipe.writeTameP
keep0_read SlotModel.DwordCompare.Write.sys_writeSplitP
end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
tamexd_read SlotModel.SysTransition.PhysLocal0.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.sys_writeSplitP
end Kernel.Proofs.Direct.SlotModel.StackCopy
