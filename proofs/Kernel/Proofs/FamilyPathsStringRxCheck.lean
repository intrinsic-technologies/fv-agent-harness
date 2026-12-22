import Kernel.Proofs.NicAdminMacBaseRxCheck
import Kernel.Proofs.FamilyPathsStringPublic

namespace Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserCopy.Str (Post)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

tamex_read SlotModel.StackCopy.UserCopy.Str.entryTameP
tamex_read SlotModel.StackCopy.UserCopy.Str.copyTameP

variable {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {i : Fin 16} {s ret : Addr} {x z : View}

theorem copyTameX (c : SlotModel.UserCopy.Str.Caller i s ret x) (slot : C → i ≠ 0)
    (kfree : ∀ q, K q → ¬ KStack q)
    (away : ∀ l, l < x.regs[1].toNat → ¬ K (x.regs[6] + bump l)) :
    ∃ n, 0 < n ∧ HighCert.ATrackX w C K D J n x (Post i s ret x) :=
  StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.copyTameP c slot kfree away

theorem entryTameX (pc : x.pc = 0x203f10) (sp : x.regs[4] = s+184)
    (st : FsRun.Resolve.Stack s) (kfree : ∀ q, K q → ¬ KStack q) :
    HighCert.ATrackX w C K D J 17 x (FsRun.Resolve.Called x s) :=
  StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.entryTameP pc sp st kfree

theorem copiedTameX (call : FsRun.Resolve.Called x s z)
    (st : FsRun.Resolve.Stack s) (target : memLoad x.ram (s+184) 64 = ret)
    (caller : x.regs[7] = Kernel.Spec.Guarantees.Transport.proc KernelLinkMap.pinned i)
    (buf : FsRun.Resolve.Buffer x.regs[2])
    (layout : Direct.UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram i)
    (back : UserRun.SlotBacked x.ram i) (slot : C → i ≠ 0) (kfree : ∀ q, K q → ¬ KStack q)
    (away : ∀ l, l < 256 → ¬ K (x.regs[2] + bump l)) :
    ∃ n, 0 < n ∧ HighCert.ATrackX w C K D J n z (FsRun.Resolve.Copied x s ret) := by
  have c := call.args st caller buf layout tree back
  have len : z.regs[1].toNat = 256 := by rw [call.count]; rfl
  have off : ∀ l, l < z.regs[1].toNat → ¬ K (z.regs[6] + bump l) := by
    intro l hl
    rw [call.buf]
    exact away l (by omega)
  obtain ⟨n,pos,run⟩ := copyTameX (w := w) (D := D) (J := J) c slot kfree off
  exact ⟨n,pos,run.weaken fun _ post => call.copied st buf target post⟩

end Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str
