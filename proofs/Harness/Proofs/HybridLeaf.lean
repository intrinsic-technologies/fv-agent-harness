import Harness.Proofs.HybridExit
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

theorem translateLeafTime (o : Ordinary r) (h : Reached r k root 0x207b90)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (room : Space (r.state k).cpu.external sp 1) (low : ret.toNat < 2^32)
    (di : (reg (stage r k) 7).setWidth 32 = BitVec.ofNat 32 who.val)
    (si : reg (stage r k) 6 = va) (words : BulkRow who (r.state k).cpu.external)
    (page : Hybrid.window who va.toNat → Backed (r.state k).cpu.external
      (Hybrid.entryAddr who va.toNat) 8) :
    ∃ l, (Hybrid.baseWindow va.toNat →
        (Hybrid.translate_leaf (r.state k).cpu.external who va.toNat).isSome → l = k+38) ∧
      Back r k l root ret sp ∧ reg (stage r l) 0 =
        (Hybrid.translate_leaf (r.state k).cpu.external who va.toNat).getD 0 ∧
      Flow r k l (StackPart sp) := by
  have store : Pushed r k root 0x207b91 (sp-8) (reg (stage r k) 5) :=
    push o h (by rw [ptr]) room.fst 0x55 (by unfold PushOpcode; decide) b207b90
  obtain ⟨a,pc,idx,cx,dx,buf,b⟩ := leafInit o store.dest
    (who := who) (by rw [lo,store.regs 7 (by decide),di])
    ((store.regs 6 (by decide)).trans si) (words.move store.over.frame)
  by_cases hb : Hybrid.baseWindow va.toNat
  case neg =>
    have t := cond8 o pc 5 0x7b true (by rw [ccNotZero,b,decide_eq_false hb]; rfl)
      b207bb1 (by decide)
    have s := a.trans (retainedLeaf t)
    have high := s.still.high.trans store.high
    have row := words.move (store.over.trans (Over.plain s.still)).frame
    have out := leafHuge o t.dest ((t.regs 0).trans idx) ((t.regs 1).trans cx)
      ((t.regs 2).trans dx) ((t.regs 6).trans buf) row.toRow hb
      (fun hw => (entryMove hw high.ram).2 (page hw))
    rw [Hybrid.translate_leaf_congr (fun hw => (entryMove hw high.ram).1)] at out
    obtain ⟨l,q,body,dest,ax,part,last⟩ := out
    exact ⟨_,fun yes => (hb yes).elim,leafBack o top low store (s.trans body) dest ax part last⟩
  have t := cond8 o pc 5 0x7b false (by rw [ccNotZero,b,decide_eq_true hb]; rfl)
    b207bb1 (by decide)
  have s := a.trans (retainedLeaf t)
  have hw : Hybrid.window who va.toNat := .inl hb
  have move := entryMove hw (s.still.high.trans store.high).ram
  have row := words.move (store.over.trans (Over.plain s.still)).frame
  obtain ⟨rd,check,ax,cx',dx',buf',perm⟩ := leafSmallRead o t.dest
    ((t.regs 0).trans idx) ((t.regs 1).trans cx) ((t.regs 2).trans dx) ((t.regs 6).trans buf)
    row.toRow hb (move.2 (page hw))
  rw [entryWord,move.1] at ax perm
  let e := ramReadU64 (r.state k).cpu.external (Hybrid.entryAddr who va.toNat)
  by_cases allowed : Hybrid.permitted va.toNat e
  case neg =>
    have j := cond32 o check 5 0xed true
      (by rw [ccNotZero,perm,decide_eq_false allowed]; rfl) b207bfa (by decide)
    have fail : Hybrid.translate_leaf (r.state k).cpu.external who va.toNat = none := by
      rw [Hybrid.translate_leaf,ite_eq_left hw]
      exact ite_eq_right (fun h => allowed h.1)
    obtain ⟨l,q,body,dest,zero,part,last⟩ := leafReject o j.dest
    rw [fail]
    exact ⟨_,fun _ bad => by contradiction,
      leafBack o top low store (((s.trans rd).trans (retainedLeaf j)).trans body) dest zero part last⟩
  have j := cond32 o check 5 0xed false
    (by rw [ccNotZero,perm,decide_eq_true allowed]; rfl) b207bfa (by decide)
  obtain ⟨last,dest,val⟩ := leafSmallFrame o j.dest ((j.regs 0).trans ax)
    ((j.regs 1).trans cx') ((j.regs 2).trans dx') ((j.regs 6).trans buf') hb
  have answer : (Hybrid.translate_leaf (r.state k).cpu.external who va.toNat).getD 0 =
      frameResult who va e := by
    rw [Hybrid.translate_leaf,ite_eq_left hw,frameResult]
    change (if Hybrid.permitted va.toNat e ∧ Hybrid.frameOK who va.toNat (cr3PhysAddr e) then
      some (cr3PhysAddr e + num (Hybrid.offset va.toNat)) else none).getD 0 = _
    simp only [allowed,true_and]
    split <;> rfl
  rw [← show (if Hybrid.frameOK who va.toNat (cr3PhysAddr e) then
      cr3PhysAddr e + num (Hybrid.offset va.toNat) else 0) =
        (Hybrid.translate_leaf (r.state k).cpu.external who va.toNat).getD 0 from answer.symm]
  exact ⟨k+38,fun _ _ => rfl,leafBack o top low store
    (((s.trans rd).trans (retainedLeaf j)).trans last) dest val b207c2c b207c2d⟩

theorem translate_leaf (o : Ordinary r) (h : Reached r k root 0x207b90)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (room : Space (r.state k).cpu.external sp 1) (low : ret.toNat < 2^32)
    (di : (reg (stage r k) 7).setWidth 32 = BitVec.ofNat 32 who.val)
    (si : reg (stage r k) 6 = va) (words : BulkRow who (r.state k).cpu.external)
    (page : Hybrid.window who va.toNat → Backed (r.state k).cpu.external
      (Hybrid.entryAddr who va.toNat) 8) :
    ∃ l, Back r k l root ret sp ∧ reg (stage r l) 0 =
      (Hybrid.translate_leaf (r.state k).cpu.external who va.toNat).getD 0 ∧
      Flow r k l (StackPart sp) := by
  obtain ⟨l,_,done⟩ := translateLeafTime o h ptr top room low di si words page
  exact ⟨l,done⟩

theorem translate_leaf_base (o : Ordinary r) (h : Reached r k root 0x207b90)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (room : Space (r.state k).cpu.external sp 1) (low : ret.toNat < 2^32)
    (di : (reg (stage r k) 7).setWidth 32 = BitVec.ofNat 32 who.val)
    (si : reg (stage r k) 6 = buf) (words : BulkRow who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (hit : IsMapped live buf.toNat) :
    let l := k+38
    Back r k l root ret sp ∧ reg (stage r l) 0 = userAt (homeOf who) buf ∧
      Flow r k l (StackPart sp) := by
  obtain ⟨l,time,done⟩ := translateLeafTime o h ptr top room low di si words
    (fun _ => by rw [mappedEntry who hit]; exact leafRead hit sparse)
  rw [mappedLeaf hit sparse] at time done
  rw [time (mappedBase hit) rfl] at done
  exact done

end Transfer
end JobChannel.HTTPS.Agent.Low
