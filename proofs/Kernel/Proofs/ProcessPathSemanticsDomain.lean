import Kernel.Proofs.ProcessPathSemantics

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPath
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView.Files Kernel.Proofs.KernelObjects.Ramfs
open SlotModel SlotModel.FsRun
set_option autoImplicit false

def Absent (m : Ram) (dir : Nat) (name : List UInt8) : Prop :=
  ∀ u : Inode, u ≠ 0 → generation m u ≠ 0 → ramReadU32 m (inode u + 28) ≠ 0 →
    parent m u = dir → nameAt m u name → False

def Found (m : Ram) (dir : Nat) (name : List UInt8) (u : Inode) : Prop :=
  u ≠ 0 ∧ generation m u ≠ 0 ∧ ramReadU32 m (inode u + 28) ≠ 0 ∧
    parent m u = dir ∧ nameAt m u name

structure DomainPost (x z : View) : Prop where
  missing : z.regs[0] = 0 → memLoad z.ram x.regs[8] 32 = 0xffffffff →
    ∃ name, Name z.ram x.regs[9] name ∧ ∀ {m}, MetaAgree m x.ram →
      Absent m (memLoad z.ram x.regs[1] 32).toNat name
  named : z.regs[0] = 0 → memLoad z.ram x.regs[9] 8 ≠ 0 →
    ∃ name, Name z.ram x.regs[9] name ∧ ∀ {m}, MetaAgree m x.ram →
      ∀ u : Inode, u.val = (memLoad z.ram x.regs[8] 32).toNat →
        Found m (memLoad z.ram x.regs[1] 32).toNat name u

def DomainPlan : Prop :=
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
        ∃ z, Post a i s ret z ∧ Matches z (view c) ∧ DomainPost (view a) z)

theorem DomainPlan.plan (resolve : DomainPlan) : Plan := by
  intro w e sig a s ret i k handler inputs seg hm pc sp st target caller buf name sep out low
  obtain ⟨n,pos,run⟩ := resolve (k := k) handler inputs seg hm pc sp st target caller buf name sep out low
  refine ⟨n,pos,CopyGuard.Caller.PlanCost.weaken run ?_⟩
  rintro _ _ ⟨res,z,post,same,_⟩
  exact ⟨res,z,post,same⟩

end Kernel.Proofs.Direct.ProcessPath
