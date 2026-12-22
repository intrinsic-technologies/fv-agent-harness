import Harness.Proofs.NetBits
import Harness.Proofs.RxSums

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
variable {sum mask : B}

private theorem hiMask (f : ByteArray) (n i : Nat) :
    ((((BitVec.ofNat 32 (33+n) - BitVec.ofNat 32 i) >>> 31) - 1) &&&
      (oct f i).toBitVec.setWidth 32) = maskedByte f n i 0 := by
  rw [BitVec.and_comm,maskedByte, Nat.add_zero]
  simp

private theorem loMask (f : ByteArray) (n i : Nat) :
    ((((BitVec.ofNat 32 (33+n) + (0xffffffffffffffff : Word).setWidth 32 -
      BitVec.ofNat 32 i) >>> 31) - 1) &&&
      (oct f (i+1)).toBitVec.setWidth 32) = maskedByte f n i 1 := by
  rw [BitVec.and_comm,maskedByte,BitVec.sub_eq_add_neg (BitVec.ofNat 32 (33+n)) (BitVec.ofNat 32 1)]
  rfl

theorem even (o : Ordinary r) (src : Available r k fp cp cfg f noneAt)
    (h : Reached r k root 0x20773c) (st : Tcp r k fp f.size n i sum mask)
    (room : i+2 ≤ f.size) (bound : f.size ≤ 1514) :
    Reached r (k+18) root 0x207737 ∧ Trace r k (k+18) noneAt ∧
    R r (k+18) 4 = R r k 4 ∧
    Tcp r (k+18) fp f.size n (i+2)
      (sum + (maskedByte f n i 0 <<< 8) + maskedByte f n i 1) mask := by
  have s1 := op20773c o h
  have tr1 := s1.trace
  have s2 := op20773f o s1.dest
  have tr2 := tr1.trans s2.trace
  have s3 := op207742 o s2.dest
  have tr3 := tr2.trans s3.trace
  have s4 := op207745 o s3.dest
  have tr4 := tr3.trans s4.trace
  have m5 := (src.read tr4).frame.byte i (by omega)
  have s5 := op207748 o s4.dest (a := here fp i)
    (by rw [s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), st.si]; rw [s4.other 11 (by decide), s3.other 11 (by decide), s2.other 11 (by decide), s1.other 11 (by decide), st.idx, BitVec.shiftLeft_zero]; simp [here]) m5.backed m5.val
  have tr5 := tr4.trans s5.trace
  have s6 := op20774d o s5.dest
  have tr6 := tr5.trans s6.trace
  have s7 := op20774f o s6.dest
  have tr7 := tr6.trans s7.trace
  have s8 := op207752 o s7.dest
  have tr8 := tr7.trans s8.trace
  have s9 := op207755 o s8.dest
  have tr9 := tr8.trans s9.trace
  have s10 := op207759 o s9.dest
  have tr10 := tr9.trans s10.trace
  have s11 := op20775c o s10.dest
  have tr11 := tr10.trans s11.trace
  have s12 := op20775f o s11.dest
  have tr12 := tr11.trans s12.trace
  have m13 := (src.read tr12).frame.byte (i+1) (by omega)
  have s13 := op207762 o s12.dest (a := here fp (i+1))
    (by rw [s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide)]
        rw [s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), st.si]; rw [s12.other 11 (by decide), s11.other 11 (by decide), s10.other 11 (by decide), s9.other 11 (by decide), s8.other 11 (by decide), s7.other 11 (by decide), s6.other 11 (by decide), s5.other 11 (by decide), s4.other 11 (by decide), s3.other 11 (by decide), s2.other 11 (by decide), s1.other 11 (by decide), st.idx, BitVec.shiftLeft_zero]; simp [here, BitVec.ofNat_add,BitVec.add_assoc]) m13.backed m13.val
  have tr13 := tr12.trans s13.trace
  have s14 := op207768 o s13.dest
  have tr14 := tr13.trans s14.trace
  have s15 := op20776a o s14.dest
  have tr15 := tr14.trans s15.trace
  have s16 := op20776d o s15.dest
  have tr16 := tr15.trans s16.trace
  have s17 := op207770 o s16.dest
  have tr17 := tr16.trans s17.trace
  have s18 := Net.jump8 o s17.dest 0xc1 code207774 (by decide)
  have tr18 := tr17.trans s18.trace
  have lim := st.lim
  have acc := st.acc
  unfold dword at lim acc
  refine ⟨s18.dest,tr18,?_,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [s18.regs 4, s17.other 4 (by decide), s16.other 4 (by decide), s15.other 4 (by decide), s14.other 4 (by decide), s13.other 4 (by decide), s12.other 4 (by decide), s11.other 4 (by decide)]
    rw [s10.other 4 (by decide), s9.other 4 (by decide), s8.other 4 (by decide), s7.other 4 (by decide), s6.other 4 (by decide), s5.other 4 (by decide), s4.other 4 (by decide), s3.other 4 (by decide)]
    rw [s2.other 4 (by decide), s1.other 4 (by decide)]
  · rw [s18.regs 6, s17.other 6 (by decide), s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide)]
    rw [s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide)]
    rw [s2.other 6 (by decide), s1.other 6 (by decide), st.si]
  · unfold dword
    rw [s18.regs 2, s17.other 2 (by decide), s16.other 2 (by decide), s15.other 2 (by decide), s14.other 2 (by decide), s13.other 2 (by decide), s12.other 2 (by decide), s11.other 2 (by decide)]
    rw [s10.other 2 (by decide), s9.other 2 (by decide), s8.other 2 (by decide), s7.other 2 (by decide), s6.other 2 (by decide), s5.other 2 (by decide), s4.other 2 (by decide), s3.other 2 (by decide)]
    rw [s2.other 2 (by decide), s1.other 2 (by decide)]
    exact st.sizeEq
  · unfold dword
    rw [s18.regs 7, s17.other 7 (by decide), s16.other 7 (by decide), s15.other 7 (by decide), s14.other 7 (by decide), s13.other 7 (by decide), s12.other 7 (by decide), s11.other 7 (by decide)]
    rw [s10.other 7 (by decide), s9.other 7 (by decide), s8.other 7 (by decide), s7.other 7 (by decide), s6.other 7 (by decide), s5.other 7 (by decide), s4.other 7 (by decide), s3.other 7 (by decide)]
    rw [s2.other 7 (by decide), s1.other 7 (by decide)]
    exact st.stop
  · unfold dword
    rw [s18.regs 9, s17.other 9 (by decide), s16.other 9 (by decide), s15.other 9 (by decide), s14.other 9 (by decide), s13.other 9 (by decide), s12.other 9 (by decide), s11.other 9 (by decide)]
    rw [s10.other 9 (by decide), s9.other 9 (by decide), s8.other 9 (by decide), s7.other 9 (by decide), s6.other 9 (by decide), s5.other 9 (by decide), s4.other 9 (by decide), s3.other 9 (by decide)]
    rw [s2.other 9 (by decide), s1.other 9 (by decide)]
    exact st.lim
  · rw [s18.regs 11, s17.val, s16.other 11 (by decide), s15.other 11 (by decide), s14.other 11 (by decide), s13.other 11 (by decide), s12.other 11 (by decide), s11.other 11 (by decide)]
    rw [s10.other 11 (by decide), s9.other 11 (by decide), s8.other 11 (by decide), s7.other 11 (by decide), s6.other 11 (by decide), s5.other 11 (by decide), s4.other 11 (by decide), s3.other 11 (by decide)]
    rw [s2.other 11 (by decide), s1.other 11 (by decide), st.idx, truncNat] 
    rw [← extendNat (i+2) (by omega),BitVec.ofNat_add]; rfl
  · unfold dword
    rw [s18.regs 10, s17.other 10 (by decide), s16.val, s15.val, s15.other 10 (by decide), s14.val, s14.other 10 (by decide), s13.other 0 (by decide)]
    rw [s13.val, s13.other 10 (by decide), s12.val, s12.other 10 (by decide), s11.val, s11.other 10 (by decide), s10.val, s10.other 10 (by decide)]
    rw [s9.val, s9.other 10 (by decide), s9.other 11 (by decide), s8.other 9 (by decide), s8.val, s8.other 11 (by decide), s7.val, s7.other 9 (by decide)]
    rw [s7.other 10 (by decide), s7.other 11 (by decide), s6.val, s6.other 9 (by decide), s6.other 10 (by decide), s6.other 11 (by decide), s5.other 0 (by decide), s5.val]
    rw [s5.other 9 (by decide), s5.other 10 (by decide), s5.other 11 (by decide), s4.val, s4.other 9 (by decide), s4.other 10 (by decide), s4.other 11 (by decide), s3.val]
    rw [s3.other 9 (by decide), s3.other 10 (by decide), s3.other 11 (by decide), s2.val, s2.other 9 (by decide), s2.other 10 (by decide), s2.other 11 (by decide), s1.val]
    rw [s1.other 9 (by decide), s1.other 10 (by decide), s1.other 11 (by decide)]
    simp only [narrow32,BitVec.setWidth_eq,sum32,lim,acc,st.idx,truncNat,
      show (0 : Word).setWidth 32 = 0 by rfl,BitVec.shiftLeft_zero]
    rw [show BitVec.ofNat 32 (33+n) + 0 = BitVec.ofNat 32 (33+n) from BitVec.add_zero _, hiMask f n i,loMask f n i]
  · unfold dword
    rw [s18.regs 8, s17.other 8 (by decide), s16.other 8 (by decide), s15.other 8 (by decide), s14.other 8 (by decide), s13.other 8 (by decide), s12.other 8 (by decide), s11.other 8 (by decide)]
    rw [s10.other 8 (by decide), s9.other 8 (by decide), s8.other 8 (by decide), s7.other 8 (by decide), s6.other 8 (by decide), s5.other 8 (by decide), s4.other 8 (by decide), s3.other 8 (by decide)]
    rw [s2.other 8 (by decide), s1.other 8 (by decide)] 
    exact st.bits

theorem odd (o : Ordinary r) (src : Available r k fp cp cfg f noneAt)
    (h : Reached r k root 0x20777b) (st : Tcp r k fp f.size n i sum mask)
    (room : i+1 ≤ f.size)  :
    Reached r (k+8) root 0x207794 ∧ Trace r k (k+8) noneAt ∧
    R r (k+8) 4 = R r k 4 ∧
    dword r (k+8) 8 = mask ∧ dword r (k+8) 10 = sum + (maskedByte f n i 0 <<< 8) := by
  have s1 := op20777b o h
  have tr1 := s1.trace
  have s2 := op20777e o s1.dest
  have tr2 := tr1.trans s2.trace
  have s3 := op207781 o s2.dest
  have tr3 := tr2.trans s3.trace
  have s4 := op207784 o s3.dest
  have tr4 := tr3.trans s4.trace
  have m5 := (src.read tr4).frame.byte i (by omega)
  have s5 := op207787 o s4.dest (a := here fp i)
    (by rw [s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), st.si]; rw [s4.other 11 (by decide), s3.other 11 (by decide), s2.other 11 (by decide), s1.other 11 (by decide), st.idx, BitVec.shiftLeft_zero]; simp [here]) m5.backed m5.val
  have tr5 := tr4.trans s5.trace
  have s6 := op20778c o s5.dest
  have tr6 := tr5.trans s6.trace
  have s7 := op20778e o s6.dest
  have tr7 := tr6.trans s7.trace
  have s8 := op207791 o s7.dest
  have tr8 := tr7.trans s8.trace
  have lim := st.lim
  have acc := st.acc
  unfold dword at lim acc
  refine ⟨s8.dest,tr8,?_,?_,?_⟩
  · rw [s8.other 4 (by decide), s7.other 4 (by decide), s6.other 4 (by decide), s5.other 4 (by decide), s4.other 4 (by decide), s3.other 4 (by decide), s2.other 4 (by decide), s1.other 4 (by decide)]
  · unfold dword
    rw [s8.other 8 (by decide), s7.other 8 (by decide), s6.other 8 (by decide), s5.other 8 (by decide), s4.other 8 (by decide), s3.other 8 (by decide), s2.other 8 (by decide), s1.other 8 (by decide)]
    exact st.bits
  · unfold dword
    rw [s8.val, s7.val, s7.other 10 (by decide), s6.val, s6.other 10 (by decide), s5.other 0 (by decide), s5.val, s5.other 10 (by decide)]
    rw [s4.val, s4.other 10 (by decide), s3.val, s3.other 10 (by decide), s2.val, s2.other 10 (by decide), s1.val, s1.other 10 (by decide)]
    rw [s1.other 11 (by decide)]
    simp only [narrow32,BitVec.setWidth_eq,sum32,lim,acc,st.idx,truncNat,
      show (0 : Word).setWidth 32 = 0 by rfl]
    rw [show BitVec.ofNat 32 (33+n) + 0 = BitVec.ofNat 32 (33+n) from BitVec.add_zero _, hiMask f n i]

theorem tcpLoop (o : Ordinary r) (src : Available r k fp cp cfg f noneAt)
    (h : Reached r k root 0x207737) (st : Tcp r k fp f.size n i sum mask)
    (fuel : Nat) (room : i+fuel = f.size) (bound : f.size ≤ 1514) :
    ∃ l, Reached r l root 0x207794 ∧ Trace r k l noneAt ∧ R r l 4 = R r k 4 ∧
      dword r l 8 = mask ∧ dword r l 10 = bitsLoop f n i fuel sum := by
  induction fuel using Nat.strongRecOn generalizing k i sum with
  | ind fuel ih =>
    obtain ⟨pc,t,st',sp'⟩ := pairTest o h st bound (by omega)
    by_cases room2 : i+2 ≤ f.size
    · rw [ite_eq_right (by omega)] at pc
      obtain ⟨pc2,t2,sp2,st2⟩ := even o (src.next t) pc st' room2 bound
      obtain ⟨l,exit,tail,ptr,bits,val⟩ := ih (fuel-2) (by omega) (src.next (t.trans t2)) pc2 st2 (by omega)
      refine ⟨l,exit,(t.trans t2).trans tail,ptr.trans (sp2.trans sp'),bits,?_⟩
      rw [show fuel = (fuel-2)+2 by omega,bitsLoop]
      exact val
    · rw [ite_eq_left (by omega)] at pc
      obtain ⟨pc2,t2,st2,sp2⟩ := lastTest o pc st' bound (by omega)
      by_cases last : f.size ≤ i
      · rw [ite_eq_left last] at pc2
        rw [show fuel = 0 by omega]
        exact ⟨_,pc2,t.trans t2,sp2.trans sp',st2.bits,st2.acc⟩
      rw [ite_eq_right last] at pc2
      obtain ⟨exit,t3,sp3,bits,val⟩ := odd o (src.next (t.trans t2)) pc2 st2 (by omega)
      rw [show fuel = 1 by omega]
      exact ⟨_,exit,(t.trans t2).trans t3,sp3.trans (sp2.trans sp'),bits,val⟩

end Rx
end Net
end JobChannel.HTTPS.Agent.Low
