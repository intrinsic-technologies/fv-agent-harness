import Harness.Proofs.ForkSelected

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
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

theorem sys_fork (o : Ordinary r) (h : Reached r k root 0x2013f0)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (M r k) sp ret)
    (space : Space (M r k) sp 25) (low : ret.toNat < 2^32)
    (di : reg (stage r k) 7 = Roles.procAddr src) (facts : ForkFacts r k root src) :
    ∃ l v, SyscallResult r k l root ret sp v (ForkWrites (M r k) sp src) ∧
      ForkOutcome (M r k) (M r l) src v := by
  rcases forkFind o h ptr top space low di facts.live with
    done | ⟨l,dst,pc,saved,start,p,keep,bx,sel,room,deny,pid,first⟩
  · exact done
  exact forkSelected o pc saved start p keep bx sel room facts deny pid first

theorem sysFork_preserves_confinedFds (o : Ordinary r) (h : Reached r k root 0x2013f0)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (M r k) sp ret)
    (space : Space (M r k) sp 25) (low : ret.toNat < 2^32)
    (di : reg (stage r k) 7 = Roles.procAddr src) (facts : ForkFacts r k root src)
    (orig : ConfinedFds (M r k)) :
    ∃ l v, SyscallResult r k l root ret sp v (ForkWrites (M r k) sp src) ∧ ConfinedFds (M r l) := by
  obtain ⟨l,v,res,out⟩ := sys_fork o h ptr top space low di facts
  exact ⟨l,v,res,out.confined orig⟩

theorem sysFork_child_no_net (o : Ordinary r) (h : Reached r k root 0x2013f0)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (M r k) sp ret)
    (space : Space (M r k) sp 25) (low : ret.toNat < 2^32)
    (di : reg (stage r k) 7 = Roles.procAddr src) (facts : ForkFacts r k root src)
    (orig : ConfinedFds (M r k)) (ok : canFork (M r k) src ≠ 0)
    (pid : (nextPid (M r k)).toNat ≤ 0x7ffffffe) {cs : Fin 16}
    (first : FirstFree (M r k) cs) (fits : ¬ ImageTooLarge (M r k) cs src) :
    ∃ l, SyscallResult r k l root ret sp ((nextPid (M r k)).setWidth 64) (ForkWrites (M r k) sp src) ∧
      ForkChild (M r k) (M r l) cs src ∧ 3 ≤ cs.val ∧ canNet (M r l) cs = 0 ∧ NoBootPipes (M r l) cs := by
  obtain ⟨l,v,res,out⟩ := sys_fork o h ptr top space low di facts
  rcases out with ⟨err,_,_⟩|⟨dst,born,eq⟩
  · exfalso
    rcases err with ⟨deny,_⟩|⟨_,(⟨full,_⟩|⟨_,(⟨busy,_⟩|⟨s,free,bad,_⟩)⟩)⟩
    · exact ok deny
    · omega
    · exact busy cs first.1 cs.isLt first.2.2
    · rw [free.unique first] at bad; exact fits bad
  · subst v; have eq := born.first.unique first; subst dst
    exact ⟨l,res,born,born.noNet orig⟩

end Channel
end JobChannel.HTTPS.Agent.Low
