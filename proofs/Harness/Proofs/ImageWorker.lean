import Harness.Proofs.ImageTransfer
import Harness.Proofs.FdLifecycle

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

theorem workerBase (sp : Word) : execBase sp = sp-8-40 := by
  simp only [execBase,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem workerPointer (sp : Word) : workerSP sp = sp-8-80 := by
  simp only [workerSP,execBase,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem beyondStack (fl : Flow r k l (StackPart sp)) (bound : sp.toNat ≤ 0x1600000) :
    BeyondSlot (M r l) src i ↔ BeyondSlot (M r k) src i := by
  unfold BeyondSlot
  refine exists_congr fun j => ?_
  rw [hugeEntryLowFlow fl (fun _ hx => Nat.lt_of_lt_of_le hx.2 bound) src j.isLt]

theorem workerPrepare (o : Ordinary r) (h : Reached r k root 0x20bb40)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (M r k) sp ret)
    (space : Space (M r k) sp 13)
    (di : (reg (stage r k) 7).setWidth 32 = BitVec.ofNat 32 dst.val)
    (si : (reg (stage r k) 6).setWidth 32 = BitVec.ofNat 32 src.val)
    (live : LiveTables (M r k)) (ready : CopyReady r k root dst src) :
    ∃ l, Flow r k l (StackPart sp) ∧ CheckedImage r l (sp-8) dst src ∧
      (execBase sp).toNat ≤ sp.toNat ∧ Space (M r l) (execBase sp) 7 ∧
      Words (M r l) (execBase sp) (execWords r k ret) ∧
      ((BeyondSlot (M r k) src (Hybrid.hugePages dst) ∧ Reached r l root 0x20bd81) ∨
       (¬BeyondSlot (M r k) src (Hybrid.hugePages dst) ∧ Reached r l root 0x20bc02)) := by
  obtain ⟨s1,d1,ax,cx,r1⟩ := imageDstSize o h di live ready.layout.dstSize
  have pre : Flow r k (k+9) (StackPart sp) := .plain s1
  obtain ⟨d2,f2,sp2,bp,r2,le,room,saved⟩ := workerEnter o d1
    ((r1 4 (by decide) (by decide) (by decide)).trans ptr) (top.move s1.frame) (flowSpace pre space)
  have hd := pre.trans f2
  have hi := top.hi
  have ready2 := ready.move hd (by intro x hx; unfold StackPart at hx; omega)
  have si2 : (reg (stage r (k+17)) 6).setWidth 32 = BitVec.ofNat 32 src.val := by
    rw [r2 6 (by decide) (by decide),r1 6 (by decide) (by decide) (by decide),si]
  obtain ⟨s3,d3,dx,limit,r3⟩ := imageSrcSize o d2 si2 (live.flow hd) ready2.layout.srcSize
  have mid := hd.trans (.plain s3)
  have ready3 := ready.move mid (by intro x hx; unfold StackPart at hx; omega)
  obtain ⟨s4,d4,source,table,_,r4⟩ := imageScanStart o d3 dx (live.flow mid) ready3.layout
  have start := mid.trans (.plain s4)
  have ready4 := ready.move start (by intro x hx; unfold StackPart at hx; omega)
  have cx4 : reg (stage r (k+33)) 1 = num (Hybrid.hugePages dst) := by
    rw [r4 1 (by decide) (by decide) (by decide) (by decide),
      r3 1 (by decide) (by decide) (by decide),r2 1 (by decide) (by decide),cx]
  have bound : sp.toNat ≤ 0x1600000 := by omega
  have limit4 := (r4 14 (by decide) (by decide) (by decide) (by decide)).trans limit
  obtain ⟨l,s5,r5,out⟩ := imageScan o d4 cx4 table limit4 ready4.imgs
  have tail := (s3.trans s4).trans s5
  have same (j : BitVec 5) (ok : j = 4 ∨ j = 5 ∨ j = 0) :
      reg (stage r l) j = reg (stage r (k+17)) j := by
    rcases ok with rfl|rfl|rfl
    all_goals rw [r5 _ (by decide),r4 _ (by decide) (by decide) (by decide) (by decide),
      r3 _ (by decide) (by decide) (by decide)]
  have words : execWords r (k+9) ret = execWords r k ret := by
    unfold execWords
    rw [r1 3 (by decide) (by decide) (by decide),r1 12 (by decide) (by decide) (by decide),
      r1 13 (by decide) (by decide) (by decide),r1 14 (by decide) (by decide) (by decide),
      r1 15 (by decide) (by decide) (by decide),r1 5 (by decide) (by decide) (by decide)]
  rw [words] at saved
  rw [beyondStack start bound] at out
  refine ⟨l,hd.trans (.plain tail),⟨?_,?_,?_,?_,?_,?_⟩,le,
    flowSpace (P := fun _ => False) (.plain tail) room,saved.above (.plain tail.frame),out⟩
  · rw [same 4 (by decide),sp2,workerPointer]
  · rw [same 5 (by decide),bp]
  · rw [same 0 (by decide),r2 0 (by decide) (by decide),ax]
  · exact (r5 6 (by decide)).trans table
  · exact (r5 12 (by decide)).trans source
  · exact (r5 14 (by decide)).trans limit4

theorem copy_leaves (o : Ordinary r) (h : Reached r k root 0x20bb40)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (M r k) sp ret)
    (space : Space (M r k) sp 13) (low : ret.toNat < 2^32)
    (di : (reg (stage r k) 7).setWidth 32 = BitVec.ofNat 32 dst.val)
    (si : (reg (stage r k) 6).setWidth 32 = BitVec.ofNat 32 src.val)
    (live : LiveTables (M r k)) (ready : CopyReady r k root dst src) :
    ∃ l, (BeyondSlot (M r k) src (Hybrid.hugePages dst) ∧
      SyscallResult r k l root ret sp 0xfffffffffffffff4 (StackPart sp)) ∨
      (¬BeyondSlot (M r k) src (Hybrid.hugePages dst) ∧
      SyscallResult r k l root ret sp 0 (TableScratch sp dst) ∧
      (∀ i < 16384, CopiedEntry (M r k) (M r l) dst src i) ∧
      ∀ i < 16384, CopiedHugeEntry (M r k) (M r l) dst src i) := by
  obtain ⟨j,pre,g,le,room,saved,out⟩ := workerPrepare o h ptr top space di si live ready
  have rsp := g.ptr.trans (workerPointer sp).symm
  rcases out with ⟨bad,d⟩|⟨ok,d⟩
  · have z := op20bd81 o d
    obtain ⟨done,p,v,regs,st⟩ := workerLeave o z.dest ((z.other 4 (by decide)).trans rsp)
      (saved.above (.plain z.still.frame)) low
    exact ⟨_,.inl ⟨bad,done,p,v.trans z.val,regs,pre.trans (.plain (z.still.trans st))⟩⟩
  have bound : sp.toNat ≤ 0x1600000 := by have := top.hi; omega
  have lo := space.fst.lo
  have hi := space.fst.hi
  have ready' := ready.move pre (by intro x hx; unfold StackPart at hx; omega)
  have cells := room
  rw [workerBase] at cells
  obtain ⟨l,pc,ptr',fl,entries,huge⟩ := imageTransfer o d g (by omega) (by omega) cells
    (live.flow pre) ready' (mt (beyondStack pre bound).mp ok)
  rw [←workerBase] at fl
  have z := op20bd7d o pc
  have go := jump8 o z.dest 7 b20bd7f (by decide)
  have endPtr := (go.regs 4).trans ((z.other 4 (by decide)).trans (ptr'.trans (workerPointer sp).symm))
  have exit := z.still.trans go.still
  have old := saved.above (by
    intro x ge high
    exact fl.frame x (.inl high) fun hit => by
      have := maskAway (by omega) hit
      omega)
  obtain ⟨done,p,v,regs,st⟩ := workerLeave o go.dest endPtr (old.above (.plain exit.frame)) low
  have last := exit.trans st
  have start : Flow r k j (TableScratch sp dst) := pre.allow fun _ => Or.inl
  have mid := start.trans (fl.allow (by
    intro x hx; exact hx.imp_left fun hs => ⟨hs.1,by have := hs.2; omega⟩))
  refine ⟨_,.inr ⟨ok,⟨done,p,v.trans ((go.regs 0).trans z.val),regs,mid.trans (.plain last)⟩,?_,?_⟩⟩
  · intro i lt
    exact ((entries i lt).before ready.imgs start bound lt).after ready.imgs
      (mid.allow fun _ _ => True.intro) (P := fun _ => False) (.plain last)
      (fun _ _ => id) (fun _ _ => id) lt
  · intro i lt
    exact ((huge i lt).before ready.imgs start bound lt).after ready.imgs
      (mid.allow fun _ _ => True.intro) (P := fun _ => False) (.plain last)
      (fun _ _ => id) (fun _ _ _ _ => id) lt

end Channel
end JobChannel.HTTPS.Agent.Low
