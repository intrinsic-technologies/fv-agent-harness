import Harness.Proofs.NetBits
import Harness.Proofs.RxHeader
import Harness.Proofs.RxTcp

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

namespace Rx

private theorem result (o : Ordinary r) (h : Reached r k root 0x2077bf)
    (ptr : R r k 4 = sp) (caller : Contains (M r k) sp ret) (low : ret.toNat < 2^32)
    (ok : dword r k 8 = 0 ↔ allowedIngressFrame cfg f = true) :
    Returned r k (k+8) root sp ret noneAt (allowedIngressFrame cfg f) := by
  have s1 := op2077bf o h
  have tr1 := s1.trace
  obtain ⟨s2,g2⟩ := op2077c1 o s1.dest
  have tr2 := tr1.trans s2.trace
  have s3 := op2077c4 o s2.dest
  have tr3 := tr2.trans s3.trace
  have s4 := op2077c7 o s3.dest
  have tr4 := tr3.trans s4.trace
  have s5 := op2077c9 o s4.dest
  have tr5 := tr4.trans s5.trace
  have s6 := op2077cc o s5.dest
  have tr6 := tr5.trans s6.trace
  have s7 := op2077cf o s6.dest
  have tr7 := tr6.trans s7.trace
  have ptr' : R r (k+7) 4 = sp := by
    rw [s7.other 4 (by decide), s6.other 4 (by decide), s5.other 4 (by decide), s4.other 4 (by decide), s3.other 4 (by decide), s2.regs 4, s1.other 4 (by decide), ptr]
  have done := Net.leave o s7.dest ptr' (caller.move tr7.below) low code2077d2
  refine ⟨done.dest,tr7.trans done.trace,done.val,?_⟩
  rw [done.other 0 (by decide),s7.other 0 (by decide),s6.other 0 (by decide),
    s5.other 0 (by decide),s4.other 0 (by decide),s3.val,g2,s1.other 8 (by decide),
    s2.regs 0,s1.val,answerEq]
  exact congrArg answer (Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact ok))

private theorem inRange (o : Ordinary r) (h : Reached r k root 0x207570)
    (src : Available r k fp cp cfg f noneAt) (enough : 54 ≤ f.size) (bound : f.size ≤ 1514)
    (si : R r k 6 = fp) (di : R r k 7 = cp) (len : R r k 2 = BitVec.ofNat 64 f.size)
    (ptr : R r k 4 = sp) (caller : Contains (M r k) sp ret) (low : ret.toNat < 2^32) :
    ∃ l, Returned r k l root sp ret noneAt (allowedIngressFrame cfg f) := by
  obtain ⟨a,t,si1,dx1,sp1,check⟩ := endpoints o h src enough si di
  obtain ⟨b,u,si2,dx2,sp2,count,ok⟩ := sizes o a (src.next t) enough bound si1 (dx1.trans len) check
  have c := op207699 o b
  have d := op20769c o c.dest
  have start := ((t.trans u).trans c.trace).trans d.trace
  have si3 := (d.other 6 (by decide)).trans ((c.other 6 (by decide)).trans si2)
  obtain ⟨l,e,y,si4,dx4,sp4,m4,n4,sum⟩ := ipLoop o (src.next start) enough 10 14 0 rfl
    d.dest si3 d.val (by unfold dword; rw [d.other 10 (by decide),c.val]; rfl)
  obtain ⟨g,z,dx5,sp5,si5,n5,fold1⟩ := ipFold o e
  have beginTcp := (start.trans y).trans z
  have dx : R r (l+11) 2 = BitVec.ofNat 64 f.size := by
    rw [dx5,dx4,d.other 2 (by decide),c.other 2 (by decide),dx2]
  have cnt : dword r (l+11) 11 = BitVec.ofNat 32 (tcpCount f) := by
    unfold dword
    rw [n5,n4,d.other 11 (by decide),c.other 11 (by decide)]
    exact count
  have valid : dword r (l+11) 8 = 0 ↔
      headerOk cfg f = true ∧ csumFold (csumAddPairs f 14 10 0) = 0 := by
    rw [fold1,sum,or_zero,foldedClear,←ok]
    unfold dword
    rw [m4,d.other 8 (by decide),c.other 8 (by decide)]
  obtain ⟨j,init,sp6,tcp⟩ := seed o (src.next beginTcp) enough g (si5.trans si4) dx cnt
  have prefixTr := beginTcp.trans init
  obtain ⟨v,done,path,sp7,mask,acc⟩ := tcpLoop o (src.next prefixTr) j tcp (f.size-34) (by omega) bound
  obtain ⟨exit,tail,_,sp8,_,_,last⟩ := tcpFold o done
  have tr := (prefixTr.trans path).trans tail
  have spFinal : R r (v+11) 4 = sp := by
    rw [sp8,sp7,sp6,sp5,sp4,d.other 4 (by decide),c.other 4 (by decide),sp2,sp1,ptr]
  have small : tcpCount f ≤ 65535 := by
    unfold tcpCount
    have := (loadBe16 f 16).toNat_lt
    omega
  have verdict : dword r (v+11) 8 = 0 ↔ allowedIngressFrame cfg f = true := by
    rw [last,mask,acc,bitsLoop_eq f small 34 (f.size-34) (pseudo f (tcpCount f)) (by omega),
      show 34+tcpCount f-34 = tcpCount f by omega,or_zero,foldedClear,valid,← run_valid,
      Harness.Spec.IngressFilter.run,ite_eq_left ⟨enough,bound⟩]
    change _ ↔ ((headerOk cfg f && (csumFold (csumAddPairs f 14 10 0) == 0)) &&
      (csumFold (loop f 34 (tcpCount f) (f.size-34) (pseudo f (tcpCount f))).1 == 0)) = true
    rw [Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
  exact ⟨_,(result o exit spFinal (caller.move tr.below) low verdict).prepend tr⟩

end Rx

private theorem eth_ingress_checkRun (o : Ordinary r) (h : Reached r k root 0x207560)
    (si : R r k 6 = fp) (di : R r k 7 = cp) (len : (R r k 2).toNat = f.size)
    (ptr : R r k 4 = sp) (caller : Contains (M r k) sp ret) (low : ret.toNat < 2^32)
    (buf : 54 ≤ f.size → f.size ≤ 1514 → StoredPacket r k fp cp cfg f noneAt) :
    ∃ l, Returned r k l root sp ret noneAt (allowedIngressFrame cfg f) := by
  have a := op207560 o h
  obtain ⟨b,g⟩ := op207564 o a.dest
  have check : cc (stage r (k+2)) 7 = decide (¬ (54 ≤ f.size ∧ f.size ≤ 1514)) := by
    rw [cc,g,cmpA,a.val,←len,decide_eq_decide]
    change 1460 < (R r k 2 + 18446744073709551562).toNat ↔ _
    rw [BitVec.toNat_add]
    change 1460 < ((R r k 2).toNat + 18446744073709551562) % 2^64 ↔ _
    omega
  by_cases good : 54 ≤ f.size ∧ f.size ≤ 1514
  · have j := Net.cond32 o b.dest 7 0x263 false (by rw [check]; simp [good]) code20756a (by decide)
    have tr := (a.trace.trans b.trace).trans j.trace
    have size : R r k 2 = BitVec.ofNat 64 f.size := by rw [←len]; simp
    obtain ⟨l,call⟩ := Rx.inRange o j.dest (Available.next ((buf good.1 good.2).available o) tr)
      good.1 good.2 (by rw [j.regs,b.regs,a.other 6 (by decide),si])
      (by rw [j.regs,b.regs,a.other 7 (by decide),di])
      (by rw [j.regs,b.regs,a.other 2 (by decide),size])
      (sp := sp) (by rw [j.regs,b.regs,a.other 4 (by decide),ptr]) (caller.move tr.below) low
    exact ⟨l,call.prepend tr⟩
  · have j := Net.cond32 o b.dest 7 0x263 true (by rw [check]; simp [good]) code20756a (by decide)
    have c := op2077d3 o j.dest
    have tr := ((a.trace.trans b.trace).trans j.trace).trans c.trace
    have p : R r (k+4) 4 = sp := by rw [c.other 4 (by decide),j.regs,b.regs,a.other 4 (by decide),ptr]
    have z := Net.leave o c.dest p (caller.move tr.below) low code2077d5
    have no : allowedIngressFrame cfg f = false := by
      rw [←run_valid,Harness.Spec.IngressFilter.run,ite_eq_right good]
    exact ⟨_,z.dest,tr.trans z.trace,z.val,by rw [z.other 0 (by decide),c.val,no]; rfl⟩

end Net
open Net Kernel.Spec.PacketFilter
variable {sp ret fp cp : Word} {f : ByteArray} {cfg : FilterConfig}

theorem eth_ingress_check (o : Ordinary r) (h : Reached r k root 0x207560)
    (si : R r k 6 = fp) (di : R r k 7 = cp) (len : (R r k 2).toNat = f.size)
    (ptr : R r k 4 = sp) (caller : Contains (M r k) sp ret) (low : ret.toNat < 2^32)
    (buf : 54 ≤ f.size → f.size ≤ 1514 → StoredPacket r k fp cp cfg f noneAt) :
    ∃ l, Returned r k l root sp ret noneAt (allowedIngressFrame cfg f) ∧
      (R r l 0 = 1 ↔ allowedIngressFrame cfg f = true) ∧ (R r l 0 = 0 ↔ allowedIngressFrame cfg f = false) := by
  obtain ⟨l,z⟩ := Net.eth_ingress_checkRun o h si di len ptr caller low buf
  exact ⟨l,z,z.exactly.1,z.exactly.2⟩

end JobChannel.HTTPS.Agent.Low
