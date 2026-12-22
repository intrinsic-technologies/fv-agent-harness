import Harness.Proofs.SysFork
import Harness.Proofs.SysExecve
import Harness.Proofs.RoleFd

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
variable {s : Fin 16} {depth : Nat}

theorem globalConfinement_preserved_execve (o : Ordinary r) (h : Reached r k root 0x201980)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (room : Space (r.state k).cpu.external sp (depth+20)) (hd : 3 ≤ depth) (low : ret.toNat < 2^32)
    (di : reg (stage r k) 7 = Roles.procAddr s) (facts : ExecFacts (r.state k).cpu.external s)
    (orig : GlobalConfinement (r.state k).cpu.external)
    (cb : ExecCallbacks r root depth) :
    ∃ l v, SyscallResult r k l root ret sp v (ExecWrites sp) ∧
      GlobalConfinement (r.state l).cpu.external := by
  obtain ⟨l,v,res,outcome⟩ := sys_execve o h ptr top room hd low di facts cb
  exact ⟨l,v,res,outcome.confined orig.1,outcome.authority.preserve orig.2⟩

open Sched (M)
variable {src : Fin 16}

theorem globalConfinement_preserved_fork (o : Ordinary r) (h : Reached r k root 0x2013f0)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (M r k) sp ret)
    (space : Space (M r k) sp 25) (low : ret.toNat < 2^32)
    (di : reg (stage r k) 7 = Roles.procAddr src) (facts : ForkFacts r k root src)
    (orig : GlobalConfinement (M r k)) :
    ∃ l v, SyscallResult r k l root ret sp v (ForkWrites (M r k) sp src) ∧
      GlobalConfinement (M r l) := by
  obtain ⟨l,v,res,out⟩ := sys_fork o h ptr top space low di facts
  exact ⟨l,v,res,out.confined orig.1,out.authority orig.2⟩

end Channel
end JobChannel.HTTPS.Agent.Low
