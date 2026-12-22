import Harness.Proofs.NetBits
import Harness.Proofs.EthHeader
import Harness.Proofs.EthChecks

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open Pipes Loop

namespace Net
open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}

open Harness.Spec.IngressFilter
variable {f : ByteArray} {cfg : FilterConfig} {fp cp : Word}

namespace Egress

def scratch (sp x : Word) := octets (sp-8) x ∨ octets (sp-8-8) x

private theorem headers (o : Ordinary r) (h : Reached r k root 0x206520)
    (si : R r k 6 = fp) (di : R r k 7 = cp) (len : (R r k 2).toNat = f.size)
    (ptr : R r k 4 = sp)
    (buf : 54 ≤ f.size → f.size ≤ 1514 → StoredPacket r k fp cp cfg f (scratch sp)) :
    Denied r k root sp cfg f ∨
      ∃ l, Trace r k l noneAt ∧ Reached r l root 0x206684 ∧
        HeaderRegs r l sp fp cp f ∧ R r l 0 = 0 ∧ EarlyOK cfg f := by
  have a := op206520 o h
  obtain ⟨b,g⟩ := op206527 o a.dest
  have cmp : cc (stage r (k+2)) 2 = decide (¬(54 ≤ f.size ∧ f.size ≤ 1514)) := by
    rw [cc,g,cmpB,a.val,decide_eq_decide,←len]
    change (R r k 2 + 18446744073709550101).toNat < 18446744073709550155 ↔ _
    rw [BitVec.toNat_add]
    change ((R r k 2).toNat + 18446744073709550101) % 2^64 < 18446744073709550155 ↔ _
    omega
  by_cases good : 54 ≤ f.size ∧ f.size ≤ 1514
  case neg =>
    have j := Net.cond32 o b.dest 2 0x1b5 true (by rw [cmp]; exact decide_eq_true good) code20652d (by decide)
    refine .inl (deny o j.dest ((a.trace.trans b.trace).trans j.trace)
      (by rw [j.regs,b.regs,a.other 4 (by decide),ptr]) (Bool.eq_false_iff.mpr ?_))
    intro ok
    exact good ⟨(allowedEgressFrame_spec ok).1,(allowedEgressFrame_spec ok).2.1⟩
  obtain ⟨lo,hi⟩ := good
  have j := Net.cond32 o b.dest 2 0x1b5 false
    (by rw [cmp]; exact decide_eq_false (fun no => no ⟨lo,hi⟩)) code20652d (by decide)
  have t0 := (a.trace.trans b.trace).trans j.trace
  have args : Args r (k+3) sp fp cp f := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [j.regs,b.regs,a.other 4 (by decide),ptr]
    · rw [j.regs,b.regs,a.other 6 (by decide),si]
    · rw [j.regs,b.regs,a.other 7 (by decide),di]
    · rw [j.regs,b.regs,a.other 2 (by decide),←len]; simp
  have src : Available r k fp cp cfg f (scratch sp) := (buf lo hi).available o
  rcases mac0 o j.dest (Available.next src.only t0) lo args with no | ⟨d1,u1,a1,h3⟩
  · exact .inl (no.prepend t0)
  have t1 := t0.trans u1
  rcases mac1 o d1 (Available.next src.only t1) lo a1 with no | ⟨d2,u2,a2,h4⟩
  · exact .inl (no.prepend t1)
  have t2 := t1.trans u2
  rcases test5 o d2 (Available.next src.only t2) lo a2.ptr a2.si a2.di a2.len with
    no | ⟨d3,u3,p3,s3,i3,n3,h5,h6⟩
  · exact .inl (no.prepend t2)
  have t3 := t2.trans u3
  rcases test7 hi o d3 (Available.next src.only t3) lo p3 s3 i3 n3 with
    no | ⟨d4,u4,p4,s4,i4,n4,h7,h8⟩
  · exact .inl (no.prepend t3)
  have t4 := t3.trans u4
  rcases test9 o d4 (Available.next src.only t4) lo p4 s4 i4 n4 with
    no | ⟨d5,u5,p5,s5,i5,n5,h9,h10⟩
  · exact .inl (no.prepend t4)
  have t5 := t4.trans u5
  rcases test11 o d5 (Available.next src.only t5) lo p5 s5 i5 n5 with
    no | ⟨d6,u6,p6,s6,i6,n6,x6,y6,h11⟩
  · exact .inl (no.prepend t5)
  have t6 := t5.trans u6
  rcases test12 o d6 (Available.next src.only t6) lo p6 s6 i6 n6 x6 y6 with
    no | ⟨d7,u7,p7,s7,i7,n7,x7,y7,v7,w7,z7,h12⟩
  · exact .inl (no.prepend t6)
  exact .inr ⟨_,t6.trans u7,d7,⟨p7,s7,i7,n7,x7,y7,v7,w7⟩,z7,
    ⟨lo,hi,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩⟩

private theorem runStack (o : Ordinary r) (h : Reached r k root 0x206684)
    (a : HeaderRegs r k sp fp cp f) (zero : R r k 0 = 0) (early : EarlyOK cfg f)
    (src : Available r k fp cp cfg f (scratch sp))
    (caller : Contains (M r k) sp ret) (low : ret.toNat < 2^32)
    (bp : Cell (M r k) (sp-8)) (bx : Cell (M r k) (sp-8-8)) :
    ∃ l, Returned r k l root sp ret (scratch sp) (allowedEgressFrame cfg f) ∧
      R r l 5 = R r k 5 ∧ R r l 3 = R r k 3 := by
  obtain ⟨p,t⟩ := Net.push o h (a := sp-8) (by change R r k 4 - 8 = _; rw [a.ptr]) bp
    0x55 (by unfold PushOpcode; decide) code206684
  have m := op206685 o p.dest
  have ptr : R r (k+2) 4 = sp-8 := (m.other 4 (by decide)).trans p.ptr
  obtain ⟨q,u⟩ := Net.push o m.dest (a := sp-8-8) (by change R r (k+2) 4 - 8 = _; rw [ptr]) ((t.afterStep m.trace).cell bx)
    0x53 (by unfold PushOpcode; decide) code206688
  have n := op206689 o q.dest
  have tr : Trace r k (k+4) (scratch sp) :=
    ((t.allow (Q := scratch sp) (fun _ => Or.inl)).afterStep m.trace).trans
      ((u.allow (fun _ => Or.inr)).afterStep n.trace)
  have regs (j : BitVec 5) (u : j ≠ 4) (v : j ≠ 5) (w : j ≠ 11) :
      R r (k+4) j = R r k j :=
    (n.other j w).trans ((q.regs j u).trans ((m.other j v).trans (p.regs j u)))
  have a' : HeaderRegs r (k+4) (sp-8-8) fp cp f :=
    ⟨(n.other 4 (by decide)).trans q.ptr,
     (regs 6 (by decide) (by decide) (by decide)).trans a.si,
     (regs 7 (by decide) (by decide) (by decide)).trans a.di,
     (regs 1 (by decide) (by decide) (by decide)).trans a.total,
     (regs 2 (by decide) (by decide) (by decide)).trans a.src0,
     (regs 9 (by decide) (by decide) (by decide)).trans a.src1,
     (regs 8 (by decide) (by decide) (by decide)).trans a.dst0,
     (regs 10 (by decide) (by decide) (by decide)).trans a.dst1⟩
  have src' : Available r (k+4) fp cp cfg f noneAt := fun t => src (tr.afterStep t)
  obtain ⟨l,e,body,stack,val⟩ := checks o n.dest src' a' early
    ((regs 0 (by decide) (by decide) (by decide)).trans zero) n.val
  have allTr := tr.afterStep body
  have sep1 : (sp-8).toNat + 8 = sp.toNat := by
    have := caller.lo
    rw [BitVec.toNat_sub_of_le (by change 8 ≤ sp.toNat; omega)]
    change sp.toNat - 8 + 8 = _
    omega
  have sep2 : (sp-8-8).toNat + 8 = (sp-8).toNat := by
    have := bp.lo
    rw [BitVec.toNat_sub_of_le (by change 8 ≤ (sp-8).toNat; omega)]
    change (sp-8).toNat - 8 + 8 = _
    omega
  have retAt := allTr.slot caller (by intro x hx wr; unfold scratch octets at wr; unfold octets at hx; omega)
  have bpAt : Contains (M r l) (sp-8) (R r k 5) :=
    (m.trace.beforeStep ((u.afterStep n.trace).afterStep body)).slot
      ⟨p.keep p.entry,p.top⟩ (by intro x hx wr; unfold octets at hx wr; omega)
  have old : R r (k+2) 3 = R r k 3 := (m.other 3 (by decide)).trans (p.regs 3 (by decide))
  have bxAt : Contains (M r l) (sp-8-8) (R r k 3) :=
    Contains.move ⟨q.keep q.entry,q.top.trans old⟩ (n.trace.trans body).below
  obtain ⟨b1,t1⟩ := Net.pop o e stack bxAt 0x5b (by unfold PopOpcode; decide) (by decide) code2066e5
  obtain ⟨b2,t2⟩ := Net.pop o b1.dest (b1.ptr.trans (BitVec.sub_add_cancel ..)) (bpAt.move t1.below)
    0x5d (by unfold PopOpcode; decide) (by decide) code2066e6
  have endStep := Net.leave o b2.dest (b2.ptr.trans (BitVec.sub_add_cancel ..))
    (retAt.move (t1.trans t2).below) low code2066e7
  exact ⟨_,⟨endStep.dest,allTr.afterStep ((t1.trans t2).trans endStep.trace),endStep.val,
    (endStep.other 0 (by decide)).trans ((b2.regs 0 (by decide) (by decide)).trans
      ((b1.regs 0 (by decide) (by decide)).trans val))⟩,
    (endStep.other 5 (by decide)).trans b2.val,
    (endStep.other 3 (by decide)).trans ((b2.regs 3 (by decide) (by decide)).trans b1.val)⟩

end Egress
open Egress

private theorem eth_filter_checkRun (o : Ordinary r) (h : Reached r k root 0x206520)
    (si : R r k 6 = fp) (di : R r k 7 = cp) (len : (R r k 2).toNat = f.size)
    (ptr : R r k 4 = sp) (caller : Contains (M r k) sp ret) (low : ret.toNat < 2^32)
    (bp : Cell (M r k) (sp-8)) (bx : Cell (M r k) (sp-8-8))
    (buf : 54 ≤ f.size → f.size ≤ 1514 → StoredPacket r k fp cp cfg f (scratch sp)) :
    ∃ l, Returned r k l root sp ret (scratch sp) (allowedEgressFrame cfg f) ∧
      (¬EarlyOK cfg f → Trace r k l noneAt) := by
  rcases Egress.headers o h si di len ptr buf with ⟨l,t,e,p,z,no⟩ | ⟨l,t,e,a,z,early⟩
  · have endStep := Net.leave o e p (caller.move t.below) low code2066ea
    exact ⟨_,⟨endStep.dest,(t.trans endStep.trace).free,endStep.val,
      by rw [endStep.other 0 (by decide),z,no]; rfl⟩,fun _ => t.trans endStep.trace⟩
  · have src : Available r k fp cp cfg f (scratch sp) := (buf early.h1 early.h2).available o
    obtain ⟨j,result,_,_⟩ := Egress.runStack o e a z early (src.next t)
      (caller.move t.below) low (t.cell bp) (t.cell bx)
    exact ⟨j,result.prepend t,fun no => False.elim (no early)⟩

end Net
open Net Kernel.Spec.PacketFilter
variable {sp ret fp cp : Word} {f : ByteArray} {cfg : FilterConfig}

theorem eth_filter_check (o : Ordinary r) (h : Reached r k root 0x206520)
    (si : R r k 6 = fp) (di : R r k 7 = cp) (len : (R r k 2).toNat = f.size)
    (ptr : R r k 4 = sp) (caller : Contains (M r k) sp ret) (low : ret.toNat < 2^32)
    (bp : Cell (M r k) (sp-8)) (bx : Cell (M r k) (sp-8-8))
    (buf : 54 ≤ f.size → f.size ≤ 1514 → StoredPacket r k fp cp cfg f (Egress.scratch sp)) :
    ∃ l, Returned r k l root sp ret (Egress.scratch sp) (allowedEgressFrame cfg f) ∧
      (R r l 0 = 1 ↔ allowedEgressFrame cfg f = true) ∧ (R r l 0 = 0 ↔ allowedEgressFrame cfg f = false) ∧
      (¬Egress.EarlyOK cfg f → Trace r k l noneAt) := by
  obtain ⟨l,z,early⟩ := Net.eth_filter_checkRun o h si di len ptr caller low bp bx buf
  exact ⟨l,z,z.exactly.1,z.exactly.2,early⟩

end JobChannel.HTTPS.Agent.Low
