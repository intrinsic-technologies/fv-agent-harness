import Kernel.Proofs.ProcessFileRegularState
import Kernel.Proofs.ProcessPathSemanticsDomain

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode)
open SlotModel SlotModel.FsRun
set_option autoImplicit false

def DirTag (m : Ram) (u : Inode) : Prop :=
  inoMode m u.val &&& 0xf000 = 0x4000

def LiveDir (m : Ram) (u : Inode) : Prop :=
  inoId m u.val ≠ 0 ∧ DirTag m u

structure Parents (m : Ram) : Prop where
  root : LiveDir m 0
  linked : inoNlink m 0 ≠ 0
  self : inoParent m 0 = 0
  active : ∀ u, DirTag m u → inoId m u.val ≠ 0
  up : ∀ u, DirTag m u → ∃ p : Inode, (inoParent m u.val).toNat = p.val ∧
    LiveDir m p ∧ inoNlink m p.val ≠ 0
  detached : ∀ u, DirTag m u → inoNlink m u.val = 0 → inoParent m u.val = 0

structure LivePost (x z : View) (i : Fin 16) : Prop where
  directory : z.regs[0] = 0 → memLoad z.ram x.regs[9] 8 ≠ 0 →
    ∀ {m : Ram}, MetaAgree m x.ram →
      ∃ d : Inode, d.val = (memLoad z.ram x.regs[1] 32).toNat ∧ DirTag m d
  selected : z.regs[0] = 0 → ∀ {m : Ram}, MetaAgree m x.ram → Parents m →
    ∀ {d : Inode}, d.val = (Resolve.cwd x.ram i).toNat → inoId m d.val ≠ 0 →
    ∀ u : Inode, u.val = (memLoad z.ram x.regs[8] 32).toNat → inoId m u.val ≠ 0

def LivePlan : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState}
    {s ret : Addr} {i : Fin 16} {k : Nat},
    KernelHandler w e sig → FamilyFiles.ResolveInputs w e i a →
    KernelState a → restricted w a.cpu.external →
    (view a).pc = 0x203f10 → (view a).regs[4] = s+184 →
    Resolve.Stack s → memLoad (view a).ram (s+184) 64 = ret →
    (view a).regs[7] = Transport.proc KernelLinkMap.pinned i →
    Resolve.Buffer (view a).regs[2] → Resolve.NameBuf (view a).regs[9] →
    Separate (view a).regs[2] 256 (view a).regs[9] 61 → Resolve.Outputs (view a) s →
    ret.toNat < 2^30 →
    ∃ cost, 0 < cost ∧ ProcessFiles.Ordinary.Cost e sig (Resolve.CallTickS w e sig) cost k a
      (fun t c => Resolve.CallResult w e sig k a s ret t c ∧
        ∃ z, ProcessPath.Post a i s ret z ∧ Matches z (view c) ∧
          ProcessPath.DomainPost (view a) z ∧ LivePost (view a) z i)

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
