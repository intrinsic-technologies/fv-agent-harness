import Kernel.Proofs.FamilyPathsResolveTracks
import Kernel.Proofs.UserCopyTrackStr
import Kernel.Proofs.UserCopyCallerBuffers

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b : PlatformState} {k n : Nat} {o : StepObs} {s ret : Addr} {i : Fin 16}
  {x : View} {Q : View → Prop}

abbrev CopyTrackU (i : Fin 16) (w : InitialWorld) :=
  HighCert.ATrackUS (CopyGuard.Entry i) w True StackCopy.PhysKeep (fun _ => False) (fun _ _ => False)

copyu_read SlotModel.FsRun.Resolve.copyEntryS

theorem copyEntryU (pc : x.pc = 0x203f10) (sp : x.regs[4] = s+184) (st : Stack s) :
    CopyTrackU i w 17 x (Called x s) :=
  StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.copyEntryS pc sp st

theorem copyBodyU {z : View} (call : Called x s z) (st : Stack s)
    (target : memLoad x.ram (s+184) 64 = ret)
    (caller : x.regs[7] = proc lm i) (buf : Buffer x.regs[2])
    (layout : Direct.UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram i)
    (back : UserRun.SlotBacked x.ram i) (slot : i ≠ 0)
    (exactBuf : x.regs[2] = 0x629300 ∨ x.regs[2] = 0x629440) :
    ∃ n, 0 < n ∧ CopyTrackU i w n z (Copied x s ret) := by
  have c := call.args st caller buf layout tree back
  have off : ∀ l, l < z.regs[1].toNat → ¬ StackCopy.PhysKeep (z.regs[6] + bump l) := by
    intro l hl
    rw [call.count] at hl
    rw [call.buf]
    exact pathOff buf l hl
  have mark := CopyGuard.Entry.path c call.buf call.count exactBuf
  obtain ⟨n,pos,run⟩ := StackCopy.UserCopy.Str.copyUS (P := CopyGuard.Entry i)
    (w := w) (C := True) (K := StackCopy.PhysKeep) (D := fun _ => False) (J := fun _ _ => False)
    c (fun _ => slot) (fun _ h hs => StackCopy.PhysKeep.stack_off hs h) off mark
  exact ⟨n,pos,run.weaken fun _ post => call.copied st buf target post⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
