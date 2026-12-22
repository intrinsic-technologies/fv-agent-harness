import Harness.Proofs.ImageCall
import Harness.Proofs.ImageWorker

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

theorem imageSizeStack (fl : Flow r k l (StackPart sp)) (bound : sp.toNat ≤ 0x1600000)
    (dst src : Fin 16) :
    ImageTooLarge (M r l) dst src ↔ ImageTooLarge (M r k) dst src := by
  have hs : (Roles.procAddr src+760).toNat = _ := procOffset src 760 (by decide)
  have := imageSizeBounds dst
  apply imageTooLarge_congr fl (fun _ hx => Nat.lt_of_lt_of_le hx.2 bound)
  · unfold imagePages
    apply keepLoad fl _ _ (by omega)
    intro x hx hit; have := hit.1; unfold RangeMask at hx; omega
  · unfold imageCapacity
    apply keepLoad fl _ _ (by omega)
    intro x hx hit; have := hit.1; unfold RangeMask at hx; omega

theorem imageInvoke (o : Ordinary r) (h : Reached r k root 0x20576a)
    (ptr : reg (stage r k) 4 = sp) (bound : sp.toNat ≤ 0x1600000)
    (room : Space (M r k) sp 14)
    (di : reg (stage r k) 7 = Roles.procAddr dst) (si : reg (stage r k) 6 = Roles.procAddr src)
    (live : LiveTables (M r k)) (ready : CopyReady r k root dst src) :
    ∃ l, reg (stage r l) 4 = sp ∧
      (∀ j, j = 12 ∨ j = 13 → reg (stage r l) j = reg (stage r k) j) ∧
      ((ImageTooLarge (M r k) dst src ∧ Reached r l root 0x2057d9 ∧
        reg (stage r l) 3 = 0xfffffffffffffff4 ∧ Flow r k l (StackPart sp)) ∨
       (¬ImageTooLarge (M r k) dst src ∧ Reached r l root 0x2057c9 ∧
        reg (stage r l) 14 = Roles.procAddr dst ∧ reg (stage r l) 15 = Roles.procAddr src ∧
        Flow r k l (TableScratch sp dst) ∧
        (∀ i < 16384, CopiedEntry (M r k) (M r l) dst src i) ∧
        ∀ i < 16384, CopiedHugeEntry (M r k) (M r l) dst src i)) := by
  obtain ⟨s1,d1,ax,cx,err,idx,r1⟩ := imageCountCheck o h di si live
  by_cases over : ImageCountTooLarge (M r k) dst src
  · rw [ite_eq_left over] at d1
    exact ⟨_,(r1 4 (by decide)).trans ptr,fun j hj => r1 j (.inr (.inr hj)),
      .inl ⟨.inl over,d1,err,.plain s1⟩⟩
  rw [ite_eq_right over] at d1
  obtain ⟨s2,d2,tgt,source,sidx,r2⟩ := imageArgs o d1 ax cx ((r1 6 (by decide)).trans si)
  have pre : Flow r k (k+19) (StackPart sp) := .plain (s1.trans s2)
  have ptr2 : reg (stage r (k+19)) 4 = sp := by
    rw [r2 4 (by decide) (by decide) (by decide) (by decide),r1 4 (by decide),ptr]
  have stk := flowSpace pre room
  have c : Pushed r (k+19) root 0x20bb40 (sp-8) 0x2057c4 :=
    call o d2 (by rw [ptr2]) stk.fst 0x637c b2057bf (by decide)
  have bd := sub8Bound stk.fst
  have push := Flow.push c bd
  have start := pre.trans push
  have args := ready.move start (by intro x hx; unfold StackPart at hx; omega)
  obtain ⟨l,out⟩ := copy_leaves (dst := dst) (src := src) o c.dest c.ptr ⟨c.keep stk.fst,c.top⟩
    (flowSpace start room.rest) (by decide)
    (by rw [c.regs 7 (by decide),r2 7 (by decide) (by decide) (by decide) (by decide),idx,imageTruncate])
    (by rw [c.regs 6 (by decide),sidx,imageTruncate]) (live.flow start) args
  have regs {P v} (res : SyscallResult r (k+20) l root 0x2057c4 (sp-8) v P) :
      reg (stage r l) 4 = sp ∧
      (∀ j, j = 12 ∨ j = 13 → reg (stage r l) j = reg (stage r k) j) ∧
      reg (stage r l) 3 = 0xfffffffffffffff4 ∧
      reg (stage r l) 14 = Roles.procAddr dst ∧ reg (stage r l) 15 = Roles.procAddr src := by
    refine ⟨res.rsp.trans (BitVec.sub_add_cancel _ _),?_,?_,?_,?_⟩
    · intro j hj
      rcases hj with rfl|rfl
      all_goals rw [res.callee _ (by decide) (by decide),c.regs _ (by decide),
        r2 _ (by decide) (by decide) (by decide) (by decide),r1 _ (by decide)]
    · rw [res.callee 3 (by decide) (by decide),c.regs 3 (by decide),
        r2 3 (by decide) (by decide) (by decide) (by decide),err]
    · rw [res.callee 14 (by decide) (by decide),c.regs 14 (by decide),tgt]
    · rw [res.callee 15 (by decide) (by decide),c.regs 15 (by decide),source]
  have eq := beyondStack (src := src) (i := Hybrid.hugePages dst) start bound
  rcases out with ⟨bad,res⟩|⟨ok,res,entries,huge⟩
  · obtain ⟨pc,st,keep⟩ := imageBranch o res.dest res.rax
    rw [ite_eq_right (by decide)] at pc
    obtain ⟨rsp,held,bx,_⟩ := regs res
    have fl := start.trans (res.flow.allow fun _ hx => ⟨hx.1,by have := hx.2; omega⟩)
    exact ⟨_,(keep 4).trans rsp,fun j hj => (keep j).trans (held j hj),
      .inl ⟨.inr (eq.mp bad),pc,(keep 3).trans bx,fl.trans (.plain st)⟩⟩
  obtain ⟨pc,st,keep⟩ := imageBranch o res.dest res.rax
  rw [ite_eq_left rfl] at pc
  obtain ⟨rsp,held,_,dstPtr,srcPtr⟩ := regs res
  have hd : Flow r k (k+20) (TableScratch sp dst) := start.allow fun _ => Or.inl
  have mid := hd.trans (res.flow.allow fun _ hit => hit.imp_left fun hx =>
    ⟨hx.1,by have := hx.2; omega⟩)
  refine ⟨_,(keep 4).trans rsp,fun j hj => (keep j).trans (held j hj),
    .inr ⟨fun bad => ok (eq.mpr (bad.resolve_left over)),pc,(keep 14).trans dstPtr,
      (keep 15).trans srcPtr,mid.trans (.plain st),?_,?_⟩⟩
  · intro i hi
    exact ((entries i hi).before ready.imgs hd bound hi).after ready.imgs
      (mid.allow fun _ _ => True.intro) (P := fun _ => False) (.plain st)
      (fun _ _ => id) (fun _ _ => id) hi
  · intro i hi
    exact ((huge i hi).before ready.imgs hd bound hi).after ready.imgs
      (mid.allow fun _ _ => True.intro) (P := fun _ => False) (.plain st)
      (fun _ _ => id) (fun _ _ _ _ => id) hi

end Channel
end JobChannel.HTTPS.Agent.Low
