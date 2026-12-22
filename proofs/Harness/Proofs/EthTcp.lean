import Harness.Proofs.NetBits
import Harness.Proofs.EthLoops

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

structure HeaderRegs (r : KernelRun) (k : Nat) (sp fp cp : Word) (f : ByteArray) : Prop where
  ptr : R r k 4 = sp
  si : R r k 6 = fp
  di : R r k 7 = cp
  total : R r k 1 = (loadBe16 f 16).toBitVec.setWidth 64
  src0 : R r k 2 = (oct f 26).toBitVec.setWidth 64
  src1 : R r k 9 = (oct f 27).toBitVec.setWidth 64
  dst0 : R r k 8 = (oct f 30).toBitVec.setWidth 64
  dst1 : R r k 10 = (oct f 31).toBitVec.setWidth 64

theorem HeaderRegs.next (a : HeaderRegs r k sp fp cp f) (p : Pres r k l 11) :
    HeaderRegs r l sp fp cp f :=
  ⟨(p.ptr (by decide)).trans a.ptr,
   (p 6 (by decide) (by decide) (by decide)).trans a.si,
   (p 7 (by decide) (by decide) (by decide)).trans a.di,
   (p 1 (by decide) (by decide) (by decide)).trans a.total,
   (p 2 (by decide) (by decide) (by decide)).trans a.src0,
   (p 9 (by decide) (by decide) (by decide)).trans a.src1,
   (p 8 (by decide) (by decide) (by decide)).trans a.dst0,
   (p 10 (by decide) (by decide) (by decide)).trans a.dst1⟩

def seed (f : ByteArray) : UInt32 :=
  (loadBe16 f 26).toUInt32 + (loadBe16 f 28).toUInt32 +
  (loadBe16 f 30).toUInt32 + (loadBe16 f 32).toUInt32 + 6 + (tcpCount f).toUInt32

private theorem reorder (a b c d x : B) :
    x + 20 + a + c + b + d + 0xfffffff2 = a+b+c+d+6+x := by
  rw [show (6 : B) = 20 + 0xfffffff2 by decide]
  ac_rfl

private theorem seedEq (f : ByteArray) (lo : 40 ≤ (loadBe16 f 16).toNat) :
    (loadBe16 f 16).toBitVec.setWidth 32 + (loadBe16 f 26).toUInt32.toBitVec +
      (loadBe16 f 30).toUInt32.toBitVec + (loadBe16 f 28).toBitVec.setWidth 32 +
      (loadBe16 f 32).toBitVec.setWidth 32 + 0xfffffff2 = (seed f).toBitVec := by
  have e : (loadBe16 f 16).toBitVec.setWidth 32 = BitVec.ofNat 32 (tcpCount f) + 20 := by
    have eq := widened (loadBe16 f 16)
    rw [show (loadBe16 f 16).toNat = tcpCount f + 20 by unfold tcpCount; omega,
      BitVec.ofNat_add] at eq
    exact eq
  rw [e,reorder]
  rfl

private theorem tcpSeed (o : Ordinary r) (h : Reached r k root 0x2066fb)
    (src : Available r k fp cp cfg f noneAt) (enough : 54 ≤ f.size)
    (lo : 40 ≤ (loadBe16 f 16).toNat) (a : HeaderRegs r k sp fp cp f)
    (cnt : dword r k 11 = BitVec.ofNat 32 (tcpCount f)) :
    Reached r (k+19) root 0x206739 ∧ Trace r k (k+19) noneAt ∧
    R r (k+19) 4 = sp ∧ R r (k+19) 6 = fp ∧ R r (k+19) 2 = BitVec.ofNat 64 (tcpCount f) ∧
    dword r (k+19) 11 = BitVec.ofNat 32 (tcpCount f) ∧ R r (k+19) 0 = 0 ∧
    dword r (k+19) 1 = (seed f).toBitVec := by
  have small : tcpCount f < 2^32 := by
    have := (loadBe16 f 16).toNat_lt
    unfold tcpCount
    omega
  unfold dword at cnt
  have s1 := op2066fb o h
  have tr1 := s1.trace
  have s2 := op2066fe o s1.dest
  have tr2 := tr1.trans s2.trace
  have m3 := (src.read tr2).frame.half 28 (by omega)
  have s3 := op206701 o s2.dest (a := here fp 28)
    (by rw [s2.other 6 (by decide), s1.other 6 (by decide), a.si] <;> rfl) m3.backed m3.val
  have tr3 := tr2.trans s3.trace
  have s4 := op206705 o s3.dest
  have tr4 := tr3.trans s4.trace
  have m5 := (src.read tr4).frame.half 32 (by omega)
  have s5 := op206709 o s4.dest (a := here fp 32)
    (by rw [s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), a.si] <;> rfl) m5.backed m5.val
  have tr5 := tr4.trans s5.trace
  have s6 := op20670e o s5.dest
  have tr6 := tr5.trans s6.trace
  have s7 := op206711 o s6.dest
  have tr7 := tr6.trans s7.trace
  have s8 := op206715 o s7.dest
  have tr8 := tr7.trans s8.trace
  have s9 := op206718 o s8.dest
  have tr9 := tr8.trans s9.trace
  have s10 := op20671d o s9.dest
  have tr10 := tr9.trans s10.trace
  have s11 := op206721 o s10.dest
  have tr11 := tr10.trans s11.trace
  have s12 := op206723 o s11.dest
  have tr12 := tr11.trans s12.trace
  have s13 := op206726 o s12.dest
  have tr13 := tr12.trans s13.trace
  have s14 := op206728 o s13.dest
  have tr14 := tr13.trans s14.trace
  have s15 := op20672b o s14.dest
  have tr15 := tr14.trans s15.trace
  obtain ⟨s16,g16⟩ := op20672e o s15.dest
  have tr16 := tr15.trans s16.trace
  have count : (R r (k+15) 11).setWidth 32 = BitVec.ofNat 32 (tcpCount f) := by
    rw [s15.other 11 (by decide), s14.other 11 (by decide), s13.other 11 (by decide), s12.other 11 (by decide), s11.other 11 (by decide), s10.other 11 (by decide), s9.other 11 (by decide), s8.other 11 (by decide)]
    rw [s7.other 11 (by decide), s6.other 11 (by decide), s5.other 11 (by decide), s4.other 11 (by decide), s3.other 11 (by decide), s2.other 11 (by decide), s1.other 11 (by decide), cnt]
  have test : cc (stage r (k+16)) 2 = decide (tcpCount f < 2) := by
    rw [cc,g16,cmpB,count,nat32 _ small]; rfl
  have s17 := Net.cond8 o s16.dest 2 0x23 false (by rw [test]; exact decide_eq_false (by unfold tcpCount; omega)) code206732 (by decide)
  have tr17 := tr16.trans s17.trace
  have s18 := op206734 o s17.dest
  have tr18 := tr17.trans s18.trace
  have s19 := op206737 o s18.dest
  have tr19 := tr18.trans s19.trace
  refine ⟨s19.dest,tr19,?_,?_,?_,?_,s19.val,?_⟩
  · rw [s19.other 4 (by decide), s18.other 4 (by decide), s17.regs 4, s16.regs 4, s15.other 4 (by decide), s14.other 4 (by decide), s13.other 4 (by decide), s12.other 4 (by decide)]
    rw [s11.other 4 (by decide), s10.other 4 (by decide), s9.other 4 (by decide), s8.other 4 (by decide), s7.other 4 (by decide), s6.other 4 (by decide), s5.other 4 (by decide), s4.other 4 (by decide)]
    rw [s3.other 4 (by decide), s2.other 4 (by decide), s1.other 4 (by decide), a.ptr]
  · rw [s19.other 6 (by decide), s18.other 6 (by decide), s17.regs 6, s16.regs 6, s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide), s12.other 6 (by decide)]
    rw [s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide)]
    rw [s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), a.si]
  · rw [s19.other 2 (by decide), s18.val, s17.regs 11, s16.regs 11, count, extendNat _ small]
  · unfold dword
    rw [s19.other 11 (by decide), s18.other 11 (by decide), s17.regs 11, s16.regs 11, count]
  · unfold dword
    rw [s19.other 1 (by decide), s18.other 1 (by decide), s17.regs 1, s16.regs 1, s15.val, s14.val, s13.val, s13.other 9 (by decide)]
    rw [s12.val, s12.other 7 (by decide), s12.other 9 (by decide), s11.val, s11.other 7 (by decide), s11.other 8 (by decide), s11.other 9 (by decide), s10.other 1 (by decide)]
    rw [s10.other 2 (by decide), s10.other 7 (by decide), s10.other 8 (by decide), s10.val, s9.other 1 (by decide), s9.other 2 (by decide), s9.other 7 (by decide), s9.other 8 (by decide)]
    rw [s9.val, s8.other 1 (by decide), s8.other 2 (by decide), s8.other 7 (by decide), s8.val, s8.other 9 (by decide), s7.other 1 (by decide), s7.other 2 (by decide)]
    rw [s7.other 7 (by decide), s7.val, s7.other 9 (by decide), s7.other 10 (by decide), s6.other 1 (by decide), s6.other 2 (by decide), s6.val, s6.other 8 (by decide)]
    rw [s6.other 9 (by decide), s6.other 10 (by decide), s5.other 1 (by decide), s5.other 2 (by decide), s5.other 7 (by decide), s5.other 8 (by decide), s5.val, s5.other 10 (by decide)]
    rw [s4.other 1 (by decide), s4.other 2 (by decide), s4.val, s4.other 8 (by decide), s4.other 10 (by decide), s3.other 1 (by decide), s3.other 2 (by decide), s3.val]
    rw [s3.other 8 (by decide), s3.other 10 (by decide), s2.other 1 (by decide), s2.val, s2.other 8 (by decide), s2.other 10 (by decide), s1.other 1 (by decide), s1.val]
    rw [s1.other 8 (by decide), s1.other 9 (by decide), s1.other 10 (by decide), a.total, a.src0, a.src1, a.dst0, a.dst1]
    simp only [narrow32,narrow16,BitVec.setWidth_eq,swap]
    rw [pair f 26,pair f 30,seedEq f lo]

private theorem verdict (o : Ordinary r) (h : Reached r k root 0x206782)
    (acc : dword r k 1 = carry (carry (csumAddBytes (seed f) f 34 (tcpCount f)).toBitVec)) :
    Reached r (k+4) root 0x2066e5 ∧ Trace r k (k+4) noneAt ∧ R r (k+4) 4 = R r k 4 ∧
    R r (k+4) 0 = answer (tcpChecksumValid f (tcpCount f)) := by
  have s1 := op206782 o h
  have tr1 := s1.trace
  obtain ⟨s2,g2⟩ := op206784 o s1.dest
  have tr2 := tr1.trans s2.trace
  have s3 := op20678a o s2.dest
  have tr3 := tr2.trans s3.trace
  have s4 := Net.jump32 o s3.dest 0xffffff53 code20678d (by decide)
  have tr4 := tr3.trans s4.trace
  refine ⟨s4.dest,tr4,?_,?_⟩
  · rw [s4.regs,s3.other 4 (by decide),s2.regs,s1.other 4 (by decide)]
  · unfold dword at acc
    rw [s4.regs,s3.val,cc,g2,cmpE,s1.other 1 (by decide),acc,s2.regs,s1.val,answerEq]
    apply congrArg answer
    rw [Bool.eq_iff_iff,decide_eq_true_eq,foldedEq,tcpChecksumValid,beq_iff_eq]
    rfl

theorem tcp (o : Ordinary r) (h : Reached r k root 0x2066fb)
    (src : Available r k fp cp cfg f noneAt) (enough : 54 ≤ f.size) (bound : f.size ≤ 1514)
    (lo : 40 ≤ (loadBe16 f 16).toNat) (eq : 14 + (loadBe16 f 16).toNat = f.size)
    (a : HeaderRegs r k sp fp cp f) (cnt : dword r k 11 = BitVec.ofNat 32 (tcpCount f)) :
    ∃ l, Reached r l root 0x2066e5 ∧ Trace r k l noneAt ∧ R r l 4 = sp ∧
      R r l 0 = answer (tcpChecksumValid f (tcpCount f)) := by
  obtain ⟨b,t,p,si,dx,n,idx,acc⟩ := tcpSeed o h src enough lo a cnt
  have fits : 34 + tcpCount f = f.size := by unfold tcpCount; omega
  have pairs : tcpCount f / 2 ≠ 0 := by omega
  obtain ⟨l,c,u,q,g,y,i,v⟩ := tcpPairs o (src.next t) fits bound (tcpCount f/2) 0 (seed f)
    (by omega) (by rw [tcpPC,ite_eq_right pairs]; exact b) si dx n idx acc
  obtain ⟨j,e,z,w,m⟩ := tcpEnd o (src.next (t.trans u)) fits bound (seed f) c g y i v
  obtain ⟨d,rip,foldTr,same,fold⟩ := tcpFold o e
  rw [m] at fold
  obtain ⟨exit,tail,ptr,val⟩ := verdict o rip fold
  exact ⟨_,exit,(((t.trans u).trans z).trans foldTr).trans tail,
    ptr.trans ((same.ptr (by decide)).trans (w.trans (q.trans p))),val⟩

end Egress
end Net
end JobChannel.HTTPS.Agent.Low
