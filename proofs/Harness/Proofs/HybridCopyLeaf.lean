import Harness.Proofs.HybridCopySpan

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.Harness (chunkMax)
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Range Moved Place virtualAt stackBelow)
variable {r : KernelRun} {k l n i j : Nat} {root buf sp ret va pa hub : Word}
variable {who : Fin 16} {mem mem' : Ram} {d : Bool}
open HybridBytes
open Pipes (Back Over)

private theorem hugeFrame {e : Word} (o : Ordinary r) (h : Reached r k root 0x207cbb)
    (di : reg (stage r k) 7 = e)
    (cx : reg (stage r k) 1 = c6iMetalLayout.slotBase who)
    (dx : reg (stage r k) 2 = num (c6iMetalLayout.slotSize who))
    (si : reg (stage r k) 6 = va) (hh : hugeVa who va.toNat)
    (valid : Hybrid.frameOK who va.toNat (cr3PhysAddr e)) :
    LeafSteps r k (k+15) ∧ Reached r (k+15) root 0x207cfd ∧
    reg (stage r (k+15)) 0 = cr3PhysAddr e + num (Hybrid.offset va.toNat) := by
  obtain ⟨al,lowerBound,bound⟩ := (Hybrid.frameOK_huge hh _).mp valid
  have a := op207cbb o h
  obtain ⟨b,z⟩ := op207cbd o a.dest
  have body := (changedLeaf a (by decide)).trans (retainedLeaf b)
  have align : cc (stage r (k+2)) 4 = decide ((cr3PhysAddr e).toNat % hugePageSize = 0) := by
    rw [z,lo,a.other 7 (by decide),di,decide_eq_decide.mpr (hugeAlign e)]
  have c := cond8 o (p := 0x207cc3) b.dest 5 0x38 false
    (by rw [ccNotZero,align,decide_eq_true al]; rfl) b207cc3 (by decide)
  have same (j : BitVec 5) (ne : j ≠ 0) :=
    (c.regs j).trans ((b.regs j).trans (a.other j ne))
  obtain ⟨lower,pc,phys,_,cx',dx',si',lt⟩ := leafHugeLower o c.dest
    ((same 7 (by decide)).trans di) ((c.regs 0).trans ((b.regs 0).trans a.val))
    ((same 1 (by decide)).trans cx) ((same 2 (by decide)).trans dx) ((same 6 (by decide)).trans si)
  have prefixSteps := (body.trans (retainedLeaf c)).trans lower
  have jump := cond8 o pc 2 0x1f false (lt.trans (decide_eq_false (Nat.not_lt.mpr lowerBound)))
    b207cdc (by decide)
  obtain ⟨upper,pc',phys',si'',le⟩ := leafHugeUpper o jump.dest ((jump.regs 7).trans phys)
    ((jump.regs 1).trans cx') ((jump.regs 2).trans dx') ((jump.regs 6).trans si')
  have prior := (prefixSteps.trans (retainedLeaf jump)).trans upper
  have t := cond8 o pc' 6 4 true (le.trans (decide_eq_true bound)) b207ceb (by decide)
  have f := op207cf1 o t.dest
  have g := op207cf7 o f.dest
  have u := op207cfa o g.dest
  have full := (((prior.trans (retainedLeaf t)).trans (changedLeaf f (by decide))).trans
    (changedLeaf g (by decide))).trans (changedLeaf u (by decide))
  refine ⟨full,u.dest,?_⟩
  rw [u.val,g.val,f.other 7 (by decide),t.regs 7,phys',f.val,lo,t.regs 6,si'',hugeOffset hh al]

private theorem hugePath (o : Ordinary r) (h : Reached r k root 0x207c2e)
    (idx : reg (stage r k) 0 = num who.val)
    (cx : reg (stage r k) 1 = c6iMetalLayout.slotBase who)
    (dx : reg (stage r k) 2 = num (c6iMetalLayout.slotSize who))
    (si : reg (stage r k) 6 = va) (words : Row who (r.state k).cpu.external)
    (hh : hugeVa who va.toNat)
    (page : Backed (r.state k).cpu.external (Hybrid.entryAddr who va.toNat) 8)
    (leaf : Hybrid.translate_leaf (r.state k).cpu.external who va.toNat = some pa) :
    LeafSteps r k (k+42) ∧ Reached r (k+42) root 0x207cfd ∧ reg (stage r (k+42)) 0 = pa := by
  obtain ⟨hw,ok,valid,eq⟩ := Hybrid.translate_leaf_iff.mp leaf
  have a := op207c2e o h
  obtain ⟨b,z⟩ := op207c31 o a.dest
  have start := (changedLeaf a (by decide)).trans (changedLeaf b (by decide))
  rw [a.val,si,decide_eq_decide.mpr (VmClock.hugeBaseTest va)] at z
  have c := cond32 o b.dest 4 0xb2 false (z.trans (decide_eq_false (Nat.not_lt.mpr hh.1))) b207c35 (by decide)
  have same (j : BitVec 5) (ne : j ≠ 7) :=
    (c.regs j).trans ((b.other j ne).trans (a.other j ne))
  obtain ⟨ranged,branch,idx',cx',dx',si',di,over⟩ := leafHugeRange o c.dest
    ((same 0 (by decide)).trans idx) ((same 1 (by decide)).trans cx)
    ((same 2 (by decide)).trans dx) ((same 6 (by decide)).trans si) hh.1
  have prior := (start.trans (retainedLeaf c)).trans ranged
  have t := cond8 o branch 3 0x6a false (over.trans (decide_eq_false (fun ne => ne hh))) b207c81 (by decide)
  have before := prior.trans (retainedLeaf t)
  have move := entryMove hw before.still.high.ram
  obtain ⟨rd,pc,val,cx'',dx'',si'',perm⟩ := leafHugeRead o t.dest
    ((t.regs 0).trans idx') ((t.regs 1).trans cx') ((t.regs 2).trans dx')
    ((t.regs 6).trans si') ((t.regs 7).trans di)
    (words.move (Over.plain before.still).frame) hh (move.2 page)
  rw [entryWord,move.1] at val perm
  have next := cond8 o pc 5 0x32 false
    (by rw [ccNotZero,perm,decide_eq_true ok]; rfl) b207cb9 (by decide)
  obtain ⟨last,dest,answer⟩ := hugeFrame o next.dest ((next.regs 7).trans val)
    ((next.regs 1).trans cx'') ((next.regs 2).trans dx'') ((next.regs 6).trans si'') hh valid
  exact ⟨((before.trans rd).trans (retainedLeaf next)).trans last,dest,answer.trans eq.symm⟩

def leafCost (va : Word) : Nat := if Hybrid.baseWindow va.toNat then 38 else 53

theorem translate_leaf (o : Ordinary r) (h : Reached r k root 0x207b90)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (room : Space (r.state k).cpu.external sp 1) (low : ret.toNat < 2^32)
    (di : (reg (stage r k) 7).setWidth 32 = BitVec.ofNat 32 who.val)
    (si : reg (stage r k) 6 = va) (words : BulkRow who (r.state k).cpu.external)
    (page : Backed (r.state k).cpu.external (Hybrid.entryAddr who va.toNat) 8)
    (leaf : Hybrid.translate_leaf (r.state k).cpu.external who va.toNat = some pa) :
    let l := k+leafCost va
    Back r k l root ret sp ∧ reg (stage r l) 0 = pa ∧ Flow r k l (StackPart sp) := by
  dsimp only [leafCost]
  by_cases hb : Hybrid.baseWindow va.toNat
  · rw [ite_eq_left hb]
    obtain ⟨l,time,back,ans,flow⟩ := translateLeafTime o h ptr top room low di si words (fun _ => page)
    rw [leaf] at time ans
    rw [←time hb rfl]
    exact ⟨back,ans,flow⟩
  rw [ite_eq_right hb]
  have hw := (Hybrid.translate_leaf_iff.mp leaf).1
  have store : Pushed r k root 0x207b91 (sp-8) (reg (stage r k) 5) :=
    push o h (by rw [ptr]) room.fst 0x55 (by unfold PushOpcode; decide) b207b90
  obtain ⟨a,pc,idx,cx,dx,buf,b⟩ := leafInit o store.dest
    (who := who) (by rw [lo,store.regs 7 (by decide),di])
    ((store.regs 6 (by decide)).trans si) (words.move store.over.frame)
  have t := cond8 o pc 5 0x7b true (by rw [ccNotZero,b,decide_eq_false hb]; rfl)
    b207bb1 (by decide)
  have s := a.trans (retainedLeaf t)
  have high := s.still.high.trans store.high
  have row := words.move (store.over.trans (Over.plain s.still)).frame
  obtain ⟨body,dest,ax⟩ := hugePath o t.dest ((t.regs 0).trans idx) ((t.regs 1).trans cx)
    ((t.regs 2).trans dx) ((t.regs 6).trans buf) row.toRow (hw.resolve_left hb)
    ((entryMove hw high.ram).2 page)
    ((Hybrid.translate_leaf_congr (fun z => (entryMove z high.ram).1)).trans leaf)
  exact leafBack o top low store (s.trans body) dest ax b207cfd b207cfe

end JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy
