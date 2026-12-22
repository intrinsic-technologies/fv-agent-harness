import Harness.Proofs.ForkImage
import Harness.Proofs.ForkPath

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

theorem forkSelected (o : Ordinary r) (h : Reached r l root 0x201455)
    (stack : ForkStack r k l sp ret) (fl : Flow r k l (StackPart sp))
    (ptr : reg (stage r l) 4 = forkSP sp) (r13 : reg (stage r l) 13 = reg (stage r k) 13)
    (bx : reg (stage r l) 3 = Roles.procAddr src) (sel : reg (stage r l) 14 = num dst.val)
    (space : Space (M r l) (forkSP sp) 20) (facts : ForkFacts r k root src)
    (ok : canFork (M r k) src ≠ 0) (pid : (nextPid (M r k)).toNat ≤ 0x7ffffffe)
    (first : FirstFree (M r k) dst) :
    ∃ t v, SyscallResult r k t root ret sp v (ForkWrites (M r k) sp src) ∧ ForkOutcome (M r k) (M r t) src v := by
  have le := stackSmall stack
  have bound := Nat.le_trans le stack.hi
  have bank := keepBank facts.bank fl (by intro z hz; exact Nat.lt_of_lt_of_le hz.2 stack.hi)
  obtain ⟨s,d,save,gs,_⟩ := saveParent o h ptr bx sel (facts.live.flow fl) facts.hardware bank bound space.fst
  rw [r13] at gs
  have stack1 := stack.save save
  have saved : Flow r k s (SaveMask sp src) := (fl.allow fun _ => Or.inl).trans
    (save.allow fun _ hz => hz.imp_left (stackExpand le))
  have ready := facts.ready dst first
  obtain ⟨t,gt,out⟩ := forkImage o d gs (flowSpace save space) bound (facts.live.flow saved)
    (ready.move saved fun _ => savedBound stack.hi)
  rcases out with ⟨bad,err,pc,ax⟩|⟨fits,image,pc,copied⟩
  · have st := stack1.move err (fun _ hz _ _ => hz.2)
    have fail := saved.trans (err.allow fun _ hz => Or.inl (stackExpand le hz))
    have res := (st.finish o pc gt.sptr gt.r13 ax fail).1
    exact ⟨_,_,forkFailed res (.inr ⟨ok,.inr ⟨pid,.inr ⟨dst,first,(savedSize saved stack.hi dst).mp bad,rfl⟩⟩⟩)⟩
  obtain ⟨u,res,born⟩ := forkPublish o pc gt stack1 saved fits image copied
    (flowSpace (save.join image) (space.limit (by decide))) facts first
  exact ⟨u,_,res,.inr ⟨dst,born,rfl⟩⟩

end Channel
end JobChannel.HTTPS.Agent.Low
