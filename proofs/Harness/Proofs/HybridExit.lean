import Harness.Proofs.HybridHuge
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
open Pipes
variable {r : KernelRun} {k l n i : Nat} {root buf sp ret va e : Word}
variable {who : Fin 16} {mem mem' : Ram} {live : Present}

open HybridBytes
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart)
variable {x y : Word}

def LeafExit (r : KernelRun) (k : Nat) (root x : Word) :=
  ∃ l q, LeafSteps r k l ∧ Reached r l root q ∧ reg (stage r l) 0 = x ∧
    Slice q [0x5d] ∧ Slice (q+1) [0xc3]

theorem LeafExit.prepend (s : LeafSteps r k l) (e : LeafExit r l root x) :
    LeafExit r k root x := by
  obtain ⟨j,q,b,h,a,p,t⟩ := e
  exact ⟨j,q,s.trans b,h,a,p,t⟩

theorem leafReject (o : Ordinary r) (h : Reached r k root 0x207ced) :
    LeafExit r k root 0 := by
  have t := op207ced o h
  exact ⟨_,0x207cef,changedLeaf t (by decide),t.dest,t.val,b207cef,b207cf0⟩

def frameResult (who : Fin 16) (va e : Word) :=
  if Hybrid.frameOK who va.toNat (cr3PhysAddr e) then
    cr3PhysAddr e + num (Hybrid.offset va.toNat) else 0

theorem leafHugeFrame (o : Ordinary r) (h : Reached r k root 0x207cbb)
    (di : reg (stage r k) 7 = e)
    (cx : reg (stage r k) 1 = c6iMetalLayout.slotBase who)
    (dx : reg (stage r k) 2 = num (c6iMetalLayout.slotSize who))
    (si : reg (stage r k) 6 = va) (hh : hugeVa who va.toNat) :
    LeafExit r k root (frameResult who va e) := by
  have a := op207cbb o h
  obtain ⟨b,z⟩ := op207cbd o a.dest
  have body := (changedLeaf a (by decide)).trans (retainedLeaf b)
  have align : cc (stage r (k+2)) 4 = decide ((cr3PhysAddr e).toNat % hugePageSize = 0) := by
    rw [z,lo,a.other 7 (by decide),di,decide_eq_decide.mpr (hugeAlign e)]
  simp only [frameResult,Hybrid.frameOK,Hybrid.huge_not_base hh,↓reduceIte]
  by_cases al : (cr3PhysAddr e).toNat % hugePageSize = 0
  case neg =>
    have t := cond8 o (p := 0x207cc3) b.dest 5 0x38 true
      (by rw [ccNotZero,align,decide_eq_false al]; rfl) b207cc3 (by decide)
    rw [ite_eq_right (fun ok => al ok.1)]
    exact ⟨_,0x207cfd,body.trans (retainedLeaf t),t.dest,
      (t.regs 0).trans ((b.regs 0).trans a.val),b207cfd,b207cfe⟩
  have c := cond8 o (p := 0x207cc3) b.dest 5 0x38 false
    (by rw [ccNotZero,align,decide_eq_true al]; rfl) b207cc3 (by decide)
  have same (j : BitVec 5) (ne : j ≠ 0) :=
    (c.regs j).trans ((b.regs j).trans (a.other j ne))
  obtain ⟨lower,pc,phys,zero,cx',dx',si',lt⟩ := leafHugeLower o c.dest
    ((same 7 (by decide)).trans di) ((c.regs 0).trans ((b.regs 0).trans a.val))
    ((same 1 (by decide)).trans cx) ((same 2 (by decide)).trans dx) ((same 6 (by decide)).trans si)
  have prefixSteps := (body.trans (retainedLeaf c)).trans lower
  by_cases outside : (cr3PhysAddr e).toNat < (c6iMetalLayout.slotBase who).toNat + userWindowSize
  · have t := cond8 o pc 2 0x1f true (lt.trans (decide_eq_true outside)) b207cdc (by decide)
    rw [ite_eq_right (fun ok => Nat.not_le.mpr outside ok.2.1)]
    exact ⟨_,0x207cfd,prefixSteps.trans (retainedLeaf t),t.dest,(t.regs 0).trans zero,b207cfd,b207cfe⟩
  have d := cond8 o pc 2 0x1f false (lt.trans (decide_eq_false outside)) b207cdc (by decide)
  obtain ⟨upper,pc',phys',si'',le⟩ := leafHugeUpper o d.dest ((d.regs 7).trans phys)
    ((d.regs 1).trans cx') ((d.regs 2).trans dx') ((d.regs 6).trans si')
  have prior := (prefixSteps.trans (retainedLeaf d)).trans upper
  by_cases bound : (cr3PhysAddr e).toNat + hugePageSize ≤
      (c6iMetalLayout.slotBase who).toNat + c6iMetalLayout.slotSize who
  case neg =>
    have t := cond8 o pc' 6 4 false (le.trans (decide_eq_false bound)) b207ceb (by decide)
    rw [ite_eq_right (fun ok => bound ok.2.2)]
    exact LeafExit.prepend (prior.trans (retainedLeaf t)) (leafReject o t.dest)
  have t := cond8 o pc' 6 4 true (le.trans (decide_eq_true bound)) b207ceb (by decide)
  have f := op207cf1 o t.dest
  have g := op207cf7 o f.dest
  have u := op207cfa o g.dest
  have full := (((prior.trans (retainedLeaf t)).trans (changedLeaf f (by decide))).trans
    (changedLeaf g (by decide))).trans (changedLeaf u (by decide))
  rw [ite_eq_left ⟨al,Nat.le_of_not_lt outside,bound⟩]
  refine ⟨_,0x207cfd,full,u.dest,?_,b207cfd,b207cfe⟩
  rw [u.val,g.val,f.other 7 (by decide),t.regs 7,phys',f.val,lo,t.regs 6,si'',hugeOffset hh al]

theorem leafHuge (o : Ordinary r) (h : Reached r k root 0x207c2e)
    (idx : reg (stage r k) 0 = num who.val)
    (cx : reg (stage r k) 1 = c6iMetalLayout.slotBase who)
    (dx : reg (stage r k) 2 = num (c6iMetalLayout.slotSize who))
    (si : reg (stage r k) 6 = va) (words : Row who (r.state k).cpu.external)
    (notBase : ¬Hybrid.baseWindow va.toNat)
    (page : Hybrid.window who va.toNat → Backed (r.state k).cpu.external
      (Hybrid.entryAddr who va.toNat) 8) :
    LeafExit r k root (Hybrid.translate_leaf (r.state k).cpu.external who va.toNat |>.getD 0) := by
  have a := op207c2e o h
  obtain ⟨b,z⟩ := op207c31 o a.dest
  have start := (changedLeaf a (by decide)).trans (changedLeaf b (by decide))
  rw [a.val,si,decide_eq_decide.mpr (VmClock.hugeBaseTest va)] at z
  rw [Hybrid.translate_leaf]
  by_cases low : va.toNat < hugeVaBase
  · have t := cond32 o b.dest 4 0xb2 true (z.trans (decide_eq_true low)) b207c35 (by decide)
    have no : ¬Hybrid.window who va.toNat := fun hw => Nat.not_le.mpr low (hw.resolve_left notBase).1
    rw [ite_eq_right no]
    exact LeafExit.prepend (start.trans (retainedLeaf t)) (leafReject o t.dest)
  have c := cond32 o b.dest 4 0xb2 false (z.trans (decide_eq_false low)) b207c35 (by decide)
  have same (j : BitVec 5) (ne : j ≠ 7) :=
    (c.regs j).trans ((b.other j ne).trans (a.other j ne))
  obtain ⟨ranged,branch,idx',cx',dx',si',di,over⟩ := leafHugeRange o c.dest
    ((same 0 (by decide)).trans idx) ((same 1 (by decide)).trans cx)
    ((same 2 (by decide)).trans dx) ((same 6 (by decide)).trans si) (Nat.le_of_not_lt low)
  have prior := (start.trans (retainedLeaf c)).trans ranged
  by_cases hh : hugeVa who va.toNat
  case neg =>
    have t := cond8 o branch 3 0x6a true (over.trans (decide_eq_true hh)) b207c81 (by decide)
    rw [ite_eq_right (fun hw => hh (hw.resolve_left notBase))]
    exact LeafExit.prepend (prior.trans (retainedLeaf t)) (leafReject o t.dest)
  have t := cond8 o branch 3 0x6a false (over.trans (decide_eq_false (fun ne => ne hh))) b207c81 (by decide)
  have before := prior.trans (retainedLeaf t)
  have hw : Hybrid.window who va.toNat := .inr hh
  have move := entryMove hw before.still.high.ram
  obtain ⟨rd,pc,val,cx'',dx'',si'',perm⟩ := leafHugeRead o t.dest
    ((t.regs 0).trans idx') ((t.regs 1).trans cx') ((t.regs 2).trans dx')
    ((t.regs 6).trans si') ((t.regs 7).trans di)
    (words.move (Over.plain before.still).frame) hh (move.2 (page hw))
  rw [entryWord,move.1] at val perm
  rw [ite_eq_left hw]
  dsimp only
  by_cases ok : Hybrid.permitted va.toNat (ramReadU64 (r.state k).cpu.external (Hybrid.entryAddr who va.toNat))
  · have next := cond8 o pc 5 0x32 false
      (by rw [ccNotZero,perm,decide_eq_true ok]; rfl) b207cb9 (by decide)
    have done := leafHugeFrame o next.dest ((next.regs 7).trans val)
      ((next.regs 1).trans cx'') ((next.regs 2).trans dx'') ((next.regs 6).trans si'') hh
    refine LeafExit.prepend ((before.trans rd).trans (retainedLeaf next)) ?_
    rw [frameResult] at done
    simp only [ok,true_and]
    split
    · rename_i yes
      rw [ite_eq_left yes] at done
      exact done
    · rename_i no
      rw [ite_eq_right no] at done
      exact done
  · have next := cond8 o pc 5 0x32 true
      (by rw [ccNotZero,perm,decide_eq_false ok]; rfl) b207cb9 (by decide)
    rw [ite_eq_right (fun both => ok both.1)]
    exact LeafExit.prepend ((before.trans rd).trans (retainedLeaf next)) (leafReject o next.dest)

end Transfer
end JobChannel.HTTPS.Agent.Low
