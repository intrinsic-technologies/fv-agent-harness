import Harness.Proofs.ForkCopyCall
import Harness.Proofs.UserCopyImage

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

theorem forkImage (o : Ordinary r) (h : Reached r k root 0x20148c)
    (g : ForkRegs r k sp x y dst src) (space : Space (M r k) sp 20)
    (bound : sp.toNat ≤ 0x1600000) (live : LiveTables (M r k)) (ready : CopyReady r k root dst src) :
    ∃ l, ForkRegs r l sp x y dst src ∧
      ((ImageTooLarge (M r k) dst src ∧ Flow r k l (StackPart sp) ∧ Reached r l root 0x2015cb ∧
        reg (stage r l) 0 = 0xfffffffffffffff4) ∨
       (¬ImageTooLarge (M r k) dst src ∧ Flow r k l (CopyWrites sp dst) ∧ Reached r l root 0x2014a0 ∧
        CopiedImage (M r k) (M r l) dst src)) := by
  obtain ⟨g2,c,fl,top,di,si,bd⟩ := forkCopyCall o h g space.fst
  have regEnd {u v P} (res : SyscallResult r (k+3) u root 0x201497 (sp-8) v P) :
      ForkRegs r u sp x y dst src := g2.call c ⟨res.dest,res.rsp,res.callee,res.flow⟩
  by_cases bad : ImageTooLarge (M r k) dst src
  · obtain ⟨_,res⟩ := user_copy_image_enomem o c.dest c.ptr top (flowSpace fl space.rest)
      (by decide) di si (live.flow fl) ((stackCopySize fl bound dst src).mpr bad)
      (ready.move fl (by intro x hx; unfold StackPart at hx; omega))
    obtain ⟨d,st,regs⟩ := copyBranch o res.dest res.rax
    rw [ite_eq_right (by decide)] at d
    exact ⟨_,(regEnd res).move (fun j _ => regs j),.inl ⟨bad,
      (fl.trans (res.flow.allow fun _ hz => ⟨hz.1,by have := hz.2; omega⟩)).trans (.plain st),d,(regs 0).trans res.rax⟩⟩
  have ok := mt (stackCopySize fl bound dst src).mp bad
  obtain ⟨l,res,image⟩ := user_copy_image o c.dest c.ptr top (flowSpace fl space.rest) (by decide) di si
    (live.flow fl) ok (ready.move fl (by intro x hx; unfold StackPart at hx; omega))
  obtain ⟨full,d,regs,copy⟩ := forkCopySuccess o bound ready.imgs fl bd res image
  exact ⟨_,(regEnd res).move (fun j _ => regs j),.inr ⟨bad,full,d,copy⟩⟩

end Channel
end JobChannel.HTTPS.Agent.Low
