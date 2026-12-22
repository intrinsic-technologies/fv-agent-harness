import Harness.Proofs.ImageHugeActive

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

theorem activeHugeEntry (o : Ordinary r) (h : Reached r k root 0x20bd1a)
    (g : ImageHugeRegs r k sp b dst src i) (locals : ImageHugeLocals (M r k) sp b dst src)
    (hs : i < Hybrid.hugePages src) (hd : i < Hybrid.hugePages dst) (bound : sp.toNat ≤ 0x1600000)
    (room : Space (M r k) sp 2) (map : ForkMap r k root dst) (imgs : Images (M r k) dst src)
    (word : reg (stage r k) 15 = imageEntry (M r k) src (16384+i))
    (act : ¬ inactivePte (imageEntry (M r k) src (16384+i))) :
    ∃ l, Reached r l root 0x20bcf0 ∧ ImageHugeRegs r l sp b dst src i ∧
      Flow r k l (HugeEntryWrites sp dst i) ∧ CopiedHugeEntry (M r k) (M r l) dst src i := by
  have lt := Nat.lt_of_lt_of_le hs (Hybrid.hugePages_le src)
  obtain ⟨d,st,init⟩ := hugeCopyStart o h g locals lt word
  have pre := Flow.plain (P := fun _ => False) st
  have inputs : HugeInputs (M r k) dst i (fromPte (imageEntry (M r k) src (16384+i))) :=
    imgs.hugePages i hs hd act
  obtain ⟨l,done,regs,fl,copied⟩ := copyHugeLoop o d init bound (flowSpace pre room)
    (map.flow pre (fun _ _ => id)) hd (inputs.move pre) (Nat.le_refl 512)
  rw [ite_eq_right (Nat.lt_irrefl _)] at done
  have data := (Flow.plain st).trans fl
  have table := data.allow (fun _ => hugeDataTable hd)
  obtain ⟨exit,out,wr,entry⟩ := hugeCopyCommit o done regs (locals.move bound table)
    (map.flow table (fun _ => maskTable bound)) (imgs.flow table bound) lt
  refine ⟨_,exit,out,(data.allow (fun _ hit => .inl ⟨hd,hit⟩)).trans (wr.allow (fun _ => Or.inr)),?_⟩
  unfold CopiedHugeEntry
  dsimp only
  rw [ite_eq_left ⟨hs,act⟩]
  refine ⟨hd,entry,?_⟩
  intro j hj t ht
  obtain ⟨dstPage,srcPage,_⟩ := inputs j hj
  refine ((dstPage.flow data).keep wr ?_ ht).trans
    ((copied j hj t ht).trans (srcPage.keep pre (fun _ _ => id) ht))
  intro x hx hit
  have := hugeCellNat dst lt
  have := ptNat dst
  have := dstPage.lo
  unfold RangeMask at *
  omega

theorem imageHugeStep (o : Ordinary r) (h : Reached r k root 0x20bd03)
    (g : ImageHugeRegs r k sp b dst src i) (locals : ImageHugeLocals (M r k) sp b dst src)
    (lt : i < 16384) (bound : sp.toNat ≤ 0x1600000) (room : Space (M r k) sp 2)
    (map : ForkMap r k root dst) (imgs : Images (M r k) dst src)
    (fits : i < Hybrid.hugePages src → ¬ inactivePte (imageEntry (M r k) src (16384+i)) →
      i < Hybrid.hugePages dst) :
    ∃ l, Reached r l root 0x20bcf0 ∧ ImageHugeRegs r l sp b dst src i ∧
      Flow r k l (HugeEntryWrites sp dst i) ∧ CopiedHugeEntry (M r k) (M r l) dst src i := by
  have tgt := imgs.hugeTarget i lt
  have wr := store20bd03 o h map tgt (fun _ hx hit => hit.2 (hugeCellContain dst lt hx))
    (by rw [g.target,g.idx,imageHugeAddr dst lt])
  obtain ⟨cmp,hf⟩ := cmp64RRStep o wr.dest 0x4c 0xf3 (by decide) rfl b20bd0b
  have flag : cc (stage r (k+2)) 3 = !decide (i < Hybrid.hugePages src) := by
    change flags _ = cmpSpec (reg (stage r (k+1)) 3) (reg (stage r (k+1)) 14) at hf
    rw [cc,hf,condHolds_3,Refine.cmpSpec_CF,wr.regs,wr.regs,g.idx,g.limit,
      num_small (by omega),num_small (Hybrid.hugePages_le src)]
  have clear : Flow r k (k+1) (HugeEntryWrites sp dst i) := wr.flow.allow fun _ => Or.inr
  have skipped {l : Nat} (st : Still r (k+1) l)
      (no : ¬(i < Hybrid.hugePages src ∧ ¬inactivePte (imageEntry (M r k) src (16384+i)))) :
      CopiedHugeEntry (M r k) (M r l) dst src i := by
    unfold CopiedHugeEntry
    dsimp only
    rw [ite_eq_right no]
    exact ((tgt.flow wr.flow).eq (P := fun _ => False) (.plain st) (fun _ _ => id)).trans wr.val
  by_cases hs : i < Hybrid.hugePages src
  case neg =>
    have br : Retained r (k+2) root 0x20bcf0 := cond8 o cmp.dest 3 0xe0 true
      (by rw [flag,decide_eq_false hs]; rfl) b20bd0e (by decide)
    have st := cmp.still.trans br.still
    exact ⟨_,br.dest,g.move (by intro j _; rw [br.regs,cmp.regs,wr.regs]),
      clear.trans (.plain st),skipped st (fun e => hs e.1)⟩
  have br : Retained r (k+2) root 0x20bd10 := cond8 o cmp.dest 3 0xe0 false
    (by rw [flag,decide_eq_true hs]; rfl) b20bd0e (by decide)
  have mid := clear.trans (.plain (cmp.still.trans br.still))
  have srcCell := (imgs.hugeSource i lt).flow mid
  have ad := hugeCellNat src lt
  have base := ptNat src
  have rd : Changed r (k+3) root 0x20bd14 15 (imageEntry (M r (k+3)) src (16384+i)) :=
    load64Step o br.dest 0x4c (by decide) 7 (.sib 0 (some 3) 3 .none) (by decide) rfl rfl b20bd10
      (a := ptCell src (16384+i))
      (by change reg (stage r (k+3)) 0 + (reg (stage r (k+3)) 3 <<< 3) + 0 = _
          rw [br.regs,cmp.regs,wr.regs,g.source,br.regs,cmp.regs,wr.regs,g.idx,imageHugeCell src lt]
          exact BitVec.add_zero _)
      ⟨by omega,by unfold ceiling; omega,srcCell.live⟩
  obtain ⟨test,z⟩ := testHugePage o rd.dest
  have e := imgs.readHuge (sp := sp)
    (mid.allow fun _ hit => hugeScratchTable (hugeEntryTable lt hit)) bound lt
  rw [rd.val,e] at z
  have check := cond8 o test.dest 4 0xd6 _ z b20bd18 (by decide)
  have dest := check.dest
  simp only [decide_eq_true_eq] at dest
  have st := (cmp.still.trans br.still).trans (rd.still.trans (test.still.trans check.still))
  have regs : ImageHugeRegs r (k+6) sp b dst src i := g.move (by
    intro j ne; rw [check.regs,test.regs,rd.other j ne,br.regs,cmp.regs,wr.regs])
  have pre := clear.trans (.plain st)
  by_cases inactive : inactivePte (imageEntry (M r k) src (16384+i))
  · rw [ite_eq_left inactive] at dest
    exact ⟨_,dest,regs,pre,skipped st (fun h => h.2 inactive)⟩
  rw [ite_eq_right inactive] at dest
  have table : Flow r k (k+6) (TableScratch sp dst) :=
    pre.allow fun _ hit => hugeScratchTable (hugeEntryTable lt hit)
  have same := imgs.readHuge table bound lt
  obtain ⟨l,d,post,tail,copied⟩ := activeHugeEntry o dest regs (locals.move bound table)
    hs (fits hs inactive) bound (flowSpace table room)
    (map.flow table (fun _ => maskTable bound)) (imgs.flow table bound)
    (by rw [check.regs,test.regs,rd.val,e,same]) (by rw [same]; exact inactive)
  exact ⟨l,d,post,pre.trans tail,copied.before imgs table bound lt⟩

end Channel
end JobChannel.HTTPS.Agent.Low
