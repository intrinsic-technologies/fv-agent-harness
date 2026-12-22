import Kernel.Proofs.FamilyPathsStringRxCheck
import Kernel.Proofs.NicAdminMacCopySRead

namespace Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserCopy.Str (Post)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

tames_read SlotModel.StackCopy.UserCopy.Str.entryTameX
tames_read SlotModel.StackCopy.UserCopy.Str.copyTameX
tames_read SlotModel.StackCopy.UserCopy.Str.copiedTameX

variable {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {i : Fin 16} {s ret : Addr} {x z : View}

theorem entryTameS (pc : x.pc = 0x203f10) (sp : x.regs[4] = s+184)
    (st : FsRun.Resolve.Stack s) (kfree : ∀ q, K q → ¬ KStack q) :
    HighCert.ATrackS w C K D J 17 x (FsRun.Resolve.Called x s) :=
  StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.entryTameX pc sp st kfree

theorem copyTameS (c : SlotModel.UserCopy.Str.Caller i s ret x) (slot : C → i ≠ 0)
    (kfree : ∀ q, K q → ¬ KStack q)
    (away : ∀ l, l < x.regs[1].toNat → ¬ K (x.regs[6] + bump l)) :
    ∃ n, 0 < n ∧ HighCert.ATrackS w C K D J n x (Post i s ret x) :=
  StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.copyTameX c slot kfree away

theorem copiedTameS (call : FsRun.Resolve.Called x s z)
    (st : FsRun.Resolve.Stack s) (target : memLoad x.ram (s+184) 64 = ret)
    (caller : x.regs[7] = Kernel.Spec.Guarantees.Transport.proc KernelLinkMap.pinned i)
    (buf : FsRun.Resolve.Buffer x.regs[2])
    (layout : Direct.UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram i)
    (back : UserRun.SlotBacked x.ram i) (slot : C → i ≠ 0) (kfree : ∀ q, K q → ¬ KStack q)
    (away : ∀ l, l < 256 → ¬ K (x.regs[2] + bump l)) :
    ∃ n, 0 < n ∧ HighCert.ATrackS w C K D J n z (FsRun.Resolve.Copied x s ret) :=
  StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.copiedTameX call st target caller buf layout tree back slot kfree away

end Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str
