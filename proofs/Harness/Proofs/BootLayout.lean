import Harness.Proofs.RamfsInit
import Harness.Proofs.SchedBase

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.Release

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Low Low.Loop Low.Channel
open Low.Sched (M D R)
open Low.Direct (Flow StackPart Protected)

variable {r : KernelRun} {k l depth : Nat} {root ret sp : Word} {s : Fin 16}

section Boot
open RamfsMut (arena noneMask)
open RamfsMut.BootFS (Cold Literals Initialized)

def BootCall (r : KernelRun) (start : Nat) :=
  ∃ k root sp ret, RamfsMut.Room (M r k) sp ∧ RamfsMut.Entry r k root 0x2037f0 sp ret ∧
    Direct.Mapped r k root ∧ Cold (M r k) ∧ Literals (M r k) ∧
    ∀ l, SyscallResult r k l root ret sp (R r l 0) (arena sp noneMask) → l ≤ start

def BootLayout (r : KernelRun) (start : Nat) :=
  ∃ k l root sp ret, k ≤ l ∧ l ≤ start ∧ RamfsMut.Entry r k root 0x2037f0 sp ret ∧
    SyscallResult r k l root ret sp (R r l 0) (arena sp noneMask) ∧
    Initialized (M r l) (R r k 7) ∧
    RamfsMut.field (M r l) 2 20 = 0 ∧ RamfsMut.field (M r l) 2 16 &&& 7 = 0 ∧
    RamfsMut.accessBits (RamfsMut.field (M r l) 2 16) (RamfsMut.field (M r l) 2 20) 2 = 0

theorem bootLayout (o : Ordinary r) (call : BootCall r k) : BootLayout r k := by
  obtain ⟨j,base,ptr,ret,room,e,map,cold,lit,before⟩ := call
  obtain ⟨l,z,init⟩ := RamfsMut.BootFS.ramfs_init o room e map cold lit
  exact ⟨j,l,base,ptr,ret,z.flow.order,before l z,e,z,init,init.keyPrivate⟩
end Boot

end JobChannel.HTTPS.Agent.Release
