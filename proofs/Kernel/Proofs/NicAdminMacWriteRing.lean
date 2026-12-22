import Kernel.Proofs.NicAdminMacWriteStage
import Kernel.Proofs.NicAdminMacWritePipe
import Kernel.Proofs.DwordCompareWriteRing
import Kernel.Proofs.DwordCompareWriteChoice

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
stack_read DwordCompare.Write.Staged.pipeReturn
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep NonRow park_kstack)
open Kernel.Proofs.Direct.FsRun.Create (delta)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {C : Prop} {i p : Fin 16} {s ret : Addr} {x : View}

theorem pipeTransferP (h : Input i s ret x) (pos : 0 < count x.regs[1]) (room : fits x p)
    (run : ∃ cost, HighCert.ATrackTP w C ParkKeep (fun _ => False) (HighCopy.PoolLog w) cost x
      (Staged x i s ret (delta p.val) true)) :
    ∃ cost, HighCert.ATrackTP w C (NonRow ParkKeep) (fun _ => False) (HighCopy.PoolLog w) cost x
      (PipeDone x i p s ret) := by
  obtain ⟨m,proof⟩ := run
  refine ⟨m+((6+(7*count x.regs[1]+3))+4),(proof.mono (fun _ hp => hp.1)).bind fun y r => ?_⟩
  exact (PrepCopy.Pipe.writeTameP p _ pos (countBound _) r.pc r.bx r.ptr).bind fun _ q =>
    HighCert.ATrackTP.ofStack
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.Staged.pipeReturn r h room q)
      (fun q hp => park_kstack q hp.1)

theorem lowStopP {n : Nat} {v : Addr} (val : v = ebadf ∨ v = epipe ∨ v = 0 ∨ v = block)
    (c : StackCopy.SCert n x (Quick x (s+80) ret v)) :
    ∃ cost, HighCert.ATrackTP w C ParkKeep (fun _ => False) (HighCopy.PoolLog w) cost x
      (LowReturn x i s ret) :=
  ⟨n,(HighCert.ATrackTP.ofStack c park_kstack).weaken fun _ q => .stop v val q⟩

theorem lowReducedP (run : ∃ n, HighCert.ATrackTP w C ParkKeep (fun _ => False)
      (HighCopy.PoolLog w) n x (LowReturn x i s ret)) :
    ∃ n, HighCert.ATrackTP w C (NonRow ParkKeep) (fun _ => False)
      (HighCopy.PoolLog w) n x (LowReturn x i s ret) := by
  obtain ⟨n,t⟩ := run
  exact ⟨n,t.mono fun _ h => h.1⟩

theorem PipePath.runP (path : PipePath i (s+80) ret x p) (hw : valid w) (Ci : C → i ≠ 0)
    (h : Input i s ret x) :
    ∃ cost, HighCert.ATrackTP w C (NonRow ParkKeep) (fun _ => False) (HighCopy.PoolLog w) cost x
      (LowReturn x i s ret) := by
  by_cases no : readers x.ram p = 0
  · exact lowReducedP <| lowStopP (.inr (.inl rfl))
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.noReaders path no)
  by_cases zero : x.regs[1] = 0
  · exact lowReducedP <| lowStopP (.inr (.inr (.inl rfl)))
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.zero path no zero)
  by_cases room : fits x p
  · rcases stageP (C := C) hw Ci h
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.transfer path no zero room)
      with ⟨bad,m,run⟩ | ⟨ok,run⟩
    · exact lowReducedP ⟨m,run.weaken fun _ q => .fail bad q⟩
    obtain ⟨m,done⟩ := pipeTransferP h (countPos zero) room run
    exact ⟨m,done.weaken fun _ q => .pipe p path no (countPos zero) room ok q⟩
  exact lowReducedP <| lowStopP (.inr (.inr (.inr rfl)))
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.blocked path no zero room)

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
