import Kernel.Proofs.ProcessPipeCallBound
import Kernel.Proofs.NicAdminMacTrapXK

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
keep_read SlotModel.DwordCompare.Write.pipeTransferP
end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
tamexd_read SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.pipeTransferP
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition (NonRow PhysKeep phys_kstack)
open Kernel.Proofs.Direct.SlotModel.DwordCompare.Write hiding stageP pipeTransferP WriteTrack
open Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
  (stageP pipeTransferP)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {C : Prop} {i p : Fin 16} {s ret : Addr}
  {x : View} {v : Addr} {n : Nat}

inductive WriteResponse (x : View) (i p : Fin 16) (s ret : Addr) (y : View) : Prop
  | broken : readers x.ram p = 0 → y.regs[0] = epipe → WriteResponse x i p s ret y
  | zero : x.regs[1] = 0 → y.regs[0] = 0 → WriteResponse x i p s ret y
  | blocked : ¬ fits x p → y.regs[0] = block → WriteResponse x i p s ret y
  | denied : result x i ≠ 0 → y.regs[0] = fault → WriteResponse x i p s ret y
  | pushed : 0 < count x.regs[1] → PipeDone x i p s ret y → WriteResponse x i p s ret y

abbrev WriteTrack (w : InitialWorld) (C : Prop) :=
  HighCert.ATrackX w C (NonRow PhysKeep) (fun _ => False) (HighCopy.PoolLog w)

private theorem quickWrite (val : v = ebadf ∨ v = epipe ∨ v = 0 ∨ v = block)
    (c : StackCopy.SCertX n x (Quick x (s+80) ret v))
    (ans : ∀ y : View, y.regs[0] = v → WriteResponse x i p s ret y) :
    ∃ cost, WriteTrack w C cost x fun y =>
      LowReturn x i s ret y ∧ WriteResponse x i p s ret y := by
  exact ⟨n,(HighCert.ATrackX.ofStack c (fun q hp => phys_kstack q hp.1)).weaken fun y q =>
    ⟨.stop v val q,ans y q.ax⟩⟩

theorem writeBody (path : PipePath i (s+80) ret x p) (hw : valid w) (Ci : C → i ≠ 0)
    (h : Input i s ret x) :
    ∃ cost, WriteTrack w C cost x fun y =>
      LowReturn x i s ret y ∧ WriteResponse x i p s ret y := by
  by_cases no : readers x.ram p = 0
  · exact quickWrite (.inr (.inl rfl))
      (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.noReaders
        path no) fun _ eq => .broken no eq
  by_cases zero : x.regs[1] = 0
  · exact quickWrite (.inr (.inr (.inl rfl)))
      (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.zero
        path no zero) fun _ eq => .zero zero eq
  by_cases room : fits x p
  · rcases stageP (C := C) hw Ci h
      (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.transfer
        path no zero room) with ⟨bad,m,run⟩ | ⟨ok,run⟩
    · exact ⟨m,(run.mono (fun _ hp => hp.1)).weaken fun _ q => ⟨.fail bad q,.denied bad q.out.ax⟩⟩
    obtain ⟨m,done⟩ := pipeTransferP h (countPos zero) room run
    exact ⟨m,done.weaken fun _ q =>
      ⟨.pipe p path no (countPos zero) room ok q,.pushed (countPos zero) q⟩⟩
  exact quickWrite (.inr (.inr (.inr rfl)))
    (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.blocked
      path no zero room) fun _ eq => .blocked room eq

end Kernel.Proofs.Direct.ProcessPipeCall

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessPipeCall (WriteResponse writeBody)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {a : PlatformState} {ret s : Addr} {j : Nat} {i p : Fin 16}

end Kernel.Proofs.Direct.SlotModel.SysTransition
