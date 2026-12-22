import Kernel.Proofs.ProcessOutReleaseFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Release
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution Kernel.Proofs.KernelObjects.Ramfs
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open ProcessView.Files (Inode generation size)
set_option autoImplicit false

def Region (u : Inode) (p : Addr) : Prop :=
  Window (inodeAddr u.val).toNat 32 p ∨ Window ((inodeAddr u.val).toNat + 40) 8256 p

def Along (s : TraceStates) (j m : Nat) : Prop :=
  ∀ u : Inode, u = 0 ∨ generation (s m).cpu.external u ≠ 0 ∨ 0 < size (s m).cpu.external u →
    ∀ k, j ≤ k → k < m →
      Frame (fun p => Region u p ∨ c6iMetalLayout.ramfsPool.contains p)
        (s k).cpu.external (s (k+1)).cpu.external

def LiveRow : Prop :=
  ∀ {w e sig b j i n ip t}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip →
    let s := traceWith e sig b
    ((regRax (s j).cpu).toNat = 5 ∨ (regRax (s j).cpu).toNat = 28) →
    j < t → (s t).cpu.CPL = 3 →
    ∃ m d, j < m ∧ m ≤ t ∧ s m = d ∧
      Assembly.Slice.AnswerStop w e sig b j i m d ∧ Along s (j+1) m

end Kernel.Proofs.Direct.ProcessOutside.Release
