import Harness.Proofs.NetBits
import Harness.Proofs.RxTailOps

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

def ipPC (n : Nat) : Word := if n = 0 then 0x2076bb else 0x2076a1

theorem ipLoop (o : Ordinary r) (src : Available r k fp cp cfg f noneAt)
    (enough : 54 ≤ f.size) (n i : Nat) (sum : UInt32) (limit : i + 2*n = 34)
    (h : Reached r k root (ipPC n)) (si : R r k 6 = fp)
    (idx : R r k 1 = BitVec.ofNat 64 i) (acc : dword r k 10 = sum.toBitVec) :
    ∃ l, Reached r l root 0x2076bb ∧ Trace r k l noneAt ∧ R r l 6 = fp ∧
      R r l 2 = R r k 2 ∧ R r l 4 = R r k 4 ∧ R r l 8 = R r k 8 ∧ R r l 11 = R r k 11 ∧
      dword r l 10 = (csumAddPairs f i n sum).toBitVec := by
  induction n generalizing k i sum with
  | zero => exact ⟨k,h,.refl,si,rfl,rfl,rfl,rfl,acc⟩
  | succ n ih =>
    have entry : Reached r k root 0x2076a1 := h
    have tr0 : Trace r k k noneAt := .refl
    have m1 := (src.read tr0).frame.byte i (by omega)
    have s1 := op2076a1 o entry (a := here fp i)
      (by rw [si]; rw [idx, BitVec.shiftLeft_zero]; simp [here]) m1.backed m1.val
    have tr1 := s1.trace
    have s2 := op2076a5 o s1.dest
    have tr2 := tr1.trans s2.trace
    have s3 := op2076a8 o s2.dest
    have tr3 := tr2.trans s3.trace
    have m4 := (src.read tr3).frame.byte (i+1) (by omega)
    have s4 := op2076ab o s3.dest (a := here fp (i+1))
      (by rw [s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si]; rw [s3.other 1 (by decide), s2.other 1 (by decide), s1.other 1 (by decide), idx, BitVec.shiftLeft_zero]; simp [here, BitVec.ofNat_add,BitVec.add_assoc]) m4.backed m4.val
    have tr4 := tr3.trans s4.trace
    have s5 := op2076b0 o s4.dest
    have tr5 := tr4.trans s5.trace
    have s6 := op2076b3 o s5.dest
    have tr6 := tr5.trans s6.trace
    obtain ⟨s7,g7⟩ := op2076b6 o s6.dest
    have tr7 := tr6.trans s7.trace
    have next : R r (k+6) 1 = BitVec.ofNat 64 (i+2) := by
      rw [s6.val, s5.other 1 (by decide), s4.other 1 (by decide), s3.other 1 (by decide), s2.other 1 (by decide), s1.other 1 (by decide), idx, truncNat]
      rw [← extendNat (i+2) (by omega),BitVec.ofNat_add]; rfl
    have test : cc (stage r (k+7)) 2 = decide (i+2 < 34) := by
      rw [cc,g7,cmpB,next,truncNat,nat32 _ (by omega)]; rfl
    have s8 := Net.cond8 o s7.dest 2 0xe6 (decide (i+2 < 34)) test code2076b9 (by decide)
    have tr8 := tr7.trans s8.trace
    have pc' : Reached r (k+8) root (ipPC n) := by
      have e := s8.dest
      by_cases hn : n = 0
      · rw [show decide (i+2 < 34) = false by simp; omega] at e
        rw [ipPC,ite_eq_left hn]
        exact e
      · rw [show decide (i+2 < 34) = true from decide_eq_true (by omega)] at e
        rw [ipPC,ite_eq_right hn]
        exact e
    have si' : R r (k+8) 6 = fp := by
      rw [s8.regs 6, s7.regs 6, s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide)]
      rw [si]
    have acc' : dword r (k+8) 10 = (sum + (loadBe16 f i).toUInt32).toBitVec := by
      unfold dword at acc ⊢
      rw [s8.regs 10, s7.regs 10, s6.other 10 (by decide), s5.val, s4.val, s4.other 10 (by decide), s3.val, s2.val]
      rw [s2.other 10 (by decide), s1.val, s1.other 10 (by decide)]
      simp only [narrow32,BitVec.setWidth_eq,acc]
      rw [BitVec.add_assoc,word_bytes]
      rfl
    obtain ⟨l,pc'',tail,si'',dx,sp,m,u,v⟩ := ih (src.next tr8) (i+2)
      (sum+(loadBe16 f i).toUInt32) (by omega) pc' si' (by rw [s8.regs,s7.regs,next]) acc'
    refine ⟨l,pc'',tr8.trans tail,si'',dx.trans ?_,sp.trans ?_,m.trans ?_,u.trans ?_,v⟩
    · rw [s8.regs 2, s7.regs 2, s6.other 2 (by decide), s5.other 2 (by decide), s4.other 2 (by decide), s3.other 2 (by decide), s2.other 2 (by decide), s1.other 2 (by decide)]
    · rw [s8.regs 4, s7.regs 4, s6.other 4 (by decide), s5.other 4 (by decide), s4.other 4 (by decide), s3.other 4 (by decide), s2.other 4 (by decide), s1.other 4 (by decide)]
    · rw [s8.regs 8, s7.regs 8, s6.other 8 (by decide), s5.other 8 (by decide), s4.other 8 (by decide), s3.other 8 (by decide), s2.other 8 (by decide), s1.other 8 (by decide)]
    · rw [s8.regs 11, s7.regs 11, s6.other 11 (by decide), s5.other 11 (by decide), s4.other 11 (by decide), s3.other 11 (by decide), s2.other 11 (by decide), s1.other 11 (by decide)]

theorem ipFold (o : Ordinary r) (h : Reached r k root 0x2076bb) :
    Reached r (k+11) root 0x2076e6 ∧ Trace r k (k+11) noneAt ∧
    R r (k+11) 2 = R r k 2 ∧ R r (k+11) 4 = R r k 4 ∧ R r (k+11) 6 = R r k 6 ∧
    R r (k+11) 11 = R r k 11 ∧
    dword r (k+11) 8 = dword r k 8 ||| folded (dword r k 10) := by
  have s1 := op2076bb o h
  have tr1 := s1.trace
  have s2 := op2076be o s1.dest
  have tr2 := tr1.trans s2.trace
  have s3 := op2076c3 o s2.dest
  have tr3 := tr2.trans s3.trace
  have s4 := op2076c7 o s3.dest
  have tr4 := tr3.trans s4.trace
  have s5 := op2076ca o s4.dest
  have tr5 := tr4.trans s5.trace
  have s6 := op2076cd o s5.dest
  have tr6 := tr5.trans s6.trace
  have s7 := op2076d2 o s6.dest
  have tr7 := tr6.trans s7.trace
  have s8 := op2076d6 o s7.dest
  have tr8 := tr7.trans s8.trace
  have s9 := op2076d9 o s8.dest
  have tr9 := tr8.trans s9.trace
  have s10 := op2076dc o s9.dest
  have tr10 := tr9.trans s10.trace
  have s11 := op2076e3 o s10.dest
  have tr11 := tr10.trans s11.trace
  refine ⟨s11.dest,tr11,?_,?_,?_,?_,?_⟩
  · rw [s11.other 2 (by decide), s10.other 2 (by decide), s9.other 2 (by decide), s8.other 2 (by decide), s7.other 2 (by decide), s6.other 2 (by decide), s5.other 2 (by decide), s4.other 2 (by decide)]
    rw [s3.other 2 (by decide), s2.other 2 (by decide), s1.other 2 (by decide)]
  · rw [s11.other 4 (by decide), s10.other 4 (by decide), s9.other 4 (by decide), s8.other 4 (by decide), s7.other 4 (by decide), s6.other 4 (by decide), s5.other 4 (by decide), s4.other 4 (by decide)]
    rw [s3.other 4 (by decide), s2.other 4 (by decide), s1.other 4 (by decide)]
  · rw [s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide)]
    rw [s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide)]
  · rw [s11.other 11 (by decide), s10.other 11 (by decide), s9.other 11 (by decide), s8.other 11 (by decide), s7.other 11 (by decide), s6.other 11 (by decide), s5.other 11 (by decide), s4.other 11 (by decide)]
    rw [s3.other 11 (by decide), s2.other 11 (by decide), s1.other 11 (by decide)]
  · unfold dword
    rw [s11.val, s10.other 8 (by decide), s10.val, s9.other 8 (by decide), s9.val, s8.other 8 (by decide), s8.val, s7.other 0 (by decide)]
    rw [s7.other 8 (by decide), s7.val, s6.val, s6.other 8 (by decide), s6.other 10 (by decide), s5.val, s5.other 8 (by decide), s5.other 10 (by decide)]
    rw [s4.other 8 (by decide), s4.val, s3.other 0 (by decide), s3.other 8 (by decide), s3.val, s2.val, s2.other 8 (by decide), s2.other 10 (by decide)]
    rw [s1.val, s1.other 8 (by decide), s1.other 10 (by decide)]
    simp only [narrow32,BitVec.setWidth_eq]
    rfl

theorem tcpFold (o : Ordinary r) (h : Reached r k root 0x207794) :
    Reached r (k+11) root 0x2077bf ∧ Trace r k (k+11) noneAt ∧
    R r (k+11) 2 = R r k 2 ∧ R r (k+11) 4 = R r k 4 ∧ R r (k+11) 6 = R r k 6 ∧
    R r (k+11) 11 = R r k 11 ∧
    dword r (k+11) 8 = dword r k 8 ||| folded (dword r k 10) := by
  have s1 := op207794 o h
  have tr1 := s1.trace
  have s2 := op207797 o s1.dest
  have tr2 := tr1.trans s2.trace
  have s3 := op20779c o s2.dest
  have tr3 := tr2.trans s3.trace
  have s4 := op2077a0 o s3.dest
  have tr4 := tr3.trans s4.trace
  have s5 := op2077a3 o s4.dest
  have tr5 := tr4.trans s5.trace
  have s6 := op2077a6 o s5.dest
  have tr6 := tr5.trans s6.trace
  have s7 := op2077ab o s6.dest
  have tr7 := tr6.trans s7.trace
  have s8 := op2077af o s7.dest
  have tr8 := tr7.trans s8.trace
  have s9 := op2077b2 o s8.dest
  have tr9 := tr8.trans s9.trace
  have s10 := op2077b5 o s9.dest
  have tr10 := tr9.trans s10.trace
  have s11 := op2077bc o s10.dest
  have tr11 := tr10.trans s11.trace
  refine ⟨s11.dest,tr11,?_,?_,?_,?_,?_⟩
  · rw [s11.other 2 (by decide), s10.other 2 (by decide), s9.other 2 (by decide), s8.other 2 (by decide), s7.other 2 (by decide), s6.other 2 (by decide), s5.other 2 (by decide), s4.other 2 (by decide)]
    rw [s3.other 2 (by decide), s2.other 2 (by decide), s1.other 2 (by decide)]
  · rw [s11.other 4 (by decide), s10.other 4 (by decide), s9.other 4 (by decide), s8.other 4 (by decide), s7.other 4 (by decide), s6.other 4 (by decide), s5.other 4 (by decide), s4.other 4 (by decide)]
    rw [s3.other 4 (by decide), s2.other 4 (by decide), s1.other 4 (by decide)]
  · rw [s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide)]
    rw [s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide)]
  · rw [s11.other 11 (by decide), s10.other 11 (by decide), s9.other 11 (by decide), s8.other 11 (by decide), s7.other 11 (by decide), s6.other 11 (by decide), s5.other 11 (by decide), s4.other 11 (by decide)]
    rw [s3.other 11 (by decide), s2.other 11 (by decide), s1.other 11 (by decide)]
  · unfold dword
    rw [s11.val, s10.other 8 (by decide), s10.val, s9.other 8 (by decide), s9.val, s8.other 8 (by decide), s8.val, s7.other 0 (by decide)]
    rw [s7.other 8 (by decide), s7.val, s6.val, s6.other 8 (by decide), s6.other 10 (by decide), s5.val, s5.other 8 (by decide), s5.other 10 (by decide)]
    rw [s4.other 8 (by decide), s4.val, s3.other 0 (by decide), s3.other 8 (by decide), s3.val, s2.val, s2.other 8 (by decide), s2.other 10 (by decide)]
    rw [s1.val, s1.other 8 (by decide), s1.other 10 (by decide)]
    simp only [narrow32,BitVec.setWidth_eq]
    rfl

structure Tcp (r : KernelRun) (k : Nat) (fp : Word) (size n i : Nat) (sum mask : B) : Prop where
  si : R r k 6 = fp
  sizeEq : dword r k 2 = BitVec.ofNat 32 size
  stop : dword r k 7 = BitVec.ofNat 32 (size-1)
  lim : dword r k 9 = BitVec.ofNat 32 (33+n)
  idx : R r k 11 = BitVec.ofNat 64 i
  acc : dword r k 10 = sum
  bits : dword r k 8 = mask

variable {sum mask : B}

theorem seed (o : Ordinary r) (src : Available r k fp cp cfg f noneAt)
    (enough : 54 ≤ f.size) (h : Reached r k root 0x2076e6) (si : R r k 6 = fp)
    (len : R r k 2 = BitVec.ofNat 64 f.size) (cnt : dword r k 11 = BitVec.ofNat 32 n) :
    Reached r (k+24) root 0x207737 ∧ Trace r k (k+24) noneAt ∧
    R r (k+24) 4 = R r k 4 ∧
    Tcp r (k+24) fp f.size n 34 (pseudo f n).toBitVec (dword r k 8) := by
  have s1 := op2076e6 o h
  have tr1 := s1.trace
  have m2 := (src.read tr1).frame.byte 26 (by omega)
  have s2 := op2076ea o s1.dest (a := here fp 26)
    (by rw [s1.other 6 (by decide), si] <;> rfl) m2.backed m2.val
  have tr2 := tr1.trans s2.trace
  have s3 := op2076ee o s2.dest
  have tr3 := tr2.trans s3.trace
  have m4 := (src.read tr3).frame.byte 27 (by omega)
  have s4 := op2076f1 o s3.dest (a := here fp 27)
    (by rw [s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m4.backed m4.val
  have tr4 := tr3.trans s4.trace
  have s5 := op2076f5 o s4.dest
  have tr5 := tr4.trans s5.trace
  have s6 := op2076f7 o s5.dest
  have tr6 := tr5.trans s6.trace
  have m7 := (src.read tr6).frame.byte 28 (by omega)
  have s7 := op2076fa o s6.dest (a := here fp 28)
    (by rw [s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m7.backed m7.val
  have tr7 := tr6.trans s7.trace
  have s8 := op2076fe o s7.dest
  have tr8 := tr7.trans s8.trace
  have m9 := (src.read tr8).frame.byte 29 (by omega)
  have s9 := op207701 o s8.dest (a := here fp 29)
    (by rw [s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide)]
        rw [si] <;> rfl) m9.backed m9.val
  have tr9 := tr8.trans s9.trace
  have s10 := op207705 o s9.dest
  have tr10 := tr9.trans s10.trace
  have s11 := op207707 o s10.dest
  have tr11 := tr10.trans s11.trace
  have m12 := (src.read tr11).frame.byte 30 (by omega)
  have s12 := op20770a o s11.dest (a := here fp 30)
    (by rw [s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide)]
        rw [s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m12.backed m12.val
  have tr12 := tr11.trans s12.trace
  have s13 := op20770e o s12.dest
  have tr13 := tr12.trans s13.trace
  have m14 := (src.read tr13).frame.byte 31 (by omega)
  have s14 := op207711 o s13.dest (a := here fp 31)
    (by rw [s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide)]
        rw [s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m14.backed m14.val
  have tr14 := tr13.trans s14.trace
  have s15 := op207715 o s14.dest
  have tr15 := tr14.trans s15.trace
  have s16 := op207717 o s15.dest
  have tr16 := tr15.trans s16.trace
  have m17 := (src.read tr16).frame.byte 32 (by omega)
  have s17 := op20771a o s16.dest (a := here fp 32)
    (by rw [s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide)]
        rw [s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide)]
        rw [si] <;> rfl) m17.backed m17.val
  have tr17 := tr16.trans s17.trace
  have s18 := op20771e o s17.dest
  have tr18 := tr17.trans s18.trace
  have m19 := (src.read tr18).frame.byte 33 (by omega)
  have s19 := op207721 o s18.dest (a := here fp 33)
    (by rw [s18.other 6 (by decide), s17.other 6 (by decide), s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide)]
        rw [s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide)]
        rw [s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m19.backed m19.val
  have tr19 := tr18.trans s19.trace
  have s20 := op207725 o s19.dest
  have tr20 := tr19.trans s20.trace
  have s21 := op207727 o s20.dest
  have tr21 := tr20.trans s21.trace
  have s22 := op20772a o s21.dest
  have tr22 := tr21.trans s22.trace
  have s23 := op20772e o s22.dest
  have tr23 := tr22.trans s23.trace
  have s24 := op207734 o s23.dest
  have tr24 := tr23.trans s24.trace
  refine ⟨s24.dest,tr24,?_,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [s24.other 4 (by decide), s23.other 4 (by decide), s22.other 4 (by decide), s21.other 4 (by decide), s20.other 4 (by decide), s19.other 4 (by decide), s18.other 4 (by decide), s17.other 4 (by decide)]
    rw [s16.other 4 (by decide), s15.other 4 (by decide), s14.other 4 (by decide), s13.other 4 (by decide), s12.other 4 (by decide), s11.other 4 (by decide), s10.other 4 (by decide), s9.other 4 (by decide)]
    rw [s8.other 4 (by decide), s7.other 4 (by decide), s6.other 4 (by decide), s5.other 4 (by decide), s4.other 4 (by decide), s3.other 4 (by decide), s2.other 4 (by decide), s1.other 4 (by decide)]
  · rw [s24.other 6 (by decide), s23.other 6 (by decide), s22.other 6 (by decide), s21.other 6 (by decide), s20.other 6 (by decide), s19.other 6 (by decide), s18.other 6 (by decide), s17.other 6 (by decide)]
    rw [s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide)]
    rw [s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide)]
    rw [si]
  · unfold dword
    rw [s24.other 2 (by decide), s23.other 2 (by decide), s22.other 2 (by decide), s21.other 2 (by decide), s20.other 2 (by decide), s19.other 2 (by decide), s18.other 2 (by decide), s17.other 2 (by decide)]
    rw [s16.other 2 (by decide), s15.other 2 (by decide), s14.other 2 (by decide), s13.other 2 (by decide), s12.other 2 (by decide), s11.other 2 (by decide), s10.other 2 (by decide), s9.other 2 (by decide)]
    rw [s8.other 2 (by decide), s7.other 2 (by decide), s6.other 2 (by decide), s5.other 2 (by decide), s4.other 2 (by decide), s3.other 2 (by decide), s2.other 2 (by decide), s1.other 2 (by decide)]
    rw [len,truncNat]
  · unfold dword
    rw [s24.val, s23.other 2 (by decide), s22.other 2 (by decide), s21.other 2 (by decide), s20.other 2 (by decide), s19.other 2 (by decide), s18.other 2 (by decide), s17.other 2 (by decide)]
    rw [s16.other 2 (by decide), s15.other 2 (by decide), s14.other 2 (by decide), s13.other 2 (by decide), s12.other 2 (by decide), s11.other 2 (by decide), s10.other 2 (by decide), s9.other 2 (by decide)]
    rw [s8.other 2 (by decide), s7.other 2 (by decide), s6.other 2 (by decide), s5.other 2 (by decide), s4.other 2 (by decide), s3.other 2 (by decide), s2.other 2 (by decide), s1.other 2 (by decide)]
    rw [len,narrow32,BitVec.setWidth_eq,sum32,truncNat]
    have e : f.size = f.size - 1 + 1 := by omega
    conv => lhs; rw [e,BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  · unfold dword at cnt ⊢
    rw [s24.other 9 (by decide), s23.other 9 (by decide), s22.val, s21.other 11 (by decide), s20.other 11 (by decide), s19.other 11 (by decide), s18.other 11 (by decide), s17.other 11 (by decide)]
    rw [s16.other 11 (by decide), s15.other 11 (by decide), s14.other 11 (by decide), s13.other 11 (by decide), s12.other 11 (by decide), s11.other 11 (by decide), s10.other 11 (by decide), s9.other 11 (by decide)]
    rw [s8.other 11 (by decide), s7.other 11 (by decide), s6.other 11 (by decide), s5.other 11 (by decide), s4.other 11 (by decide), s3.other 11 (by decide), s2.other 11 (by decide), s1.other 11 (by decide)]
    rw [narrow32,BitVec.setWidth_eq,sum32,cnt,Nat.add_comm,BitVec.ofNat_add]; rfl
  · rw [s24.other 11 (by decide), s23.val]; rfl
  · unfold dword at cnt ⊢
    rw [s24.other 10 (by decide), s23.other 10 (by decide), s22.other 10 (by decide), s21.val, s20.val, s20.other 10 (by decide), s19.other 0 (by decide), s19.val]
    rw [s19.other 10 (by decide), s18.val, s18.other 10 (by decide), s17.val, s17.other 10 (by decide), s16.val, s15.val, s15.other 10 (by decide)]
    rw [s14.other 0 (by decide), s14.val, s14.other 10 (by decide), s13.val, s13.other 10 (by decide), s12.val, s12.other 10 (by decide), s11.val]
    rw [s10.val, s10.other 10 (by decide), s9.other 0 (by decide), s9.val, s9.other 10 (by decide), s8.val, s8.other 10 (by decide), s7.val]
    rw [s7.other 10 (by decide), s6.val, s5.val, s5.other 10 (by decide), s4.other 0 (by decide), s4.val, s4.other 10 (by decide), s3.val]
    rw [s3.other 10 (by decide), s2.val, s2.other 10 (by decide), s1.val]
    simp only [narrow32,BitVec.setWidth_eq,sum32,cnt]
    rw [pair f 26,pair f 28,pair f 30,pair f 32,BitVec.add_comm (BitVec.ofNat 32 n)]
    rfl
  · unfold dword
    rw [s24.other 8 (by decide), s23.other 8 (by decide), s22.other 8 (by decide), s21.other 8 (by decide), s20.other 8 (by decide), s19.other 8 (by decide), s18.other 8 (by decide), s17.other 8 (by decide)]
    rw [s16.other 8 (by decide), s15.other 8 (by decide), s14.other 8 (by decide), s13.other 8 (by decide), s12.other 8 (by decide), s11.other 8 (by decide), s10.other 8 (by decide), s9.other 8 (by decide)]
    rw [s8.other 8 (by decide), s7.other 8 (by decide), s6.other 8 (by decide), s5.other 8 (by decide), s4.other 8 (by decide), s3.other 8 (by decide), s2.other 8 (by decide), s1.other 8 (by decide)]

theorem pairTest (o : Ordinary r) (h : Reached r k root 0x207737)
    (st : Tcp r k fp f.size n i sum mask) (bound : f.size ≤ 1514) (pos : i ≤ f.size) :
    Reached r (k+2) root (if f.size-1 ≤ i then 0x207776 else 0x20773c) ∧
    Trace r k (k+2) noneAt ∧ Tcp r (k+2) fp f.size n i sum mask ∧ R r (k+2) 4 = R r k 4 := by
  obtain ⟨s1,g⟩ := op207737 o h
  have test : cc (stage r (k+1)) 3 = decide (f.size-1 ≤ i) := by
    have stp := st.stop
    unfold dword at stp
    rw [cc,g,cmpAE,st.idx,truncNat,stp,nat32 _ (by omega),nat32 _ (by omega)]
  have s2 := Net.cond8 o s1.dest 3 0x3a _ test code20773a (by decide)
  refine ⟨?_,s1.trace.trans s2.trace,?_,(s2.regs 4).trans (s1.regs 4)⟩
  · have e := s2.dest; simp only [decide_eq_true_eq] at e; exact e
  · obtain ⟨a,b,c,d,e,f',g'⟩ := st
    constructor <;> try unfold dword
    all_goals rw [s2.regs,s1.regs]; assumption

theorem lastTest (o : Ordinary r) (h : Reached r k root 0x207776)
    (st : Tcp r k fp f.size n i sum mask) (bound : f.size ≤ 1514) (pos : i ≤ f.size) :
    Reached r (k+2) root (if f.size ≤ i then 0x207794 else 0x20777b) ∧
    Trace r k (k+2) noneAt ∧ Tcp r (k+2) fp f.size n i sum mask ∧ R r (k+2) 4 = R r k 4 := by
  obtain ⟨s1,g⟩ := op207776 o h
  have test : cc (stage r (k+1)) 3 = decide (f.size ≤ i) := by
    have size := st.sizeEq
    unfold dword at size
    rw [cc,g,cmpAE,st.idx,truncNat,size,nat32 _ (by omega),nat32 _ (by omega)]
  have s2 := Net.cond8 o s1.dest 3 0x19 _ test code207779 (by decide)
  refine ⟨?_,s1.trace.trans s2.trace,?_,(s2.regs 4).trans (s1.regs 4)⟩
  · have e := s2.dest; simp only [decide_eq_true_eq] at e; exact e
  · obtain ⟨a,b,c,d,e,f',g'⟩ := st
    constructor <;> try unfold dword
    all_goals rw [s2.regs,s1.regs]; assumption

end Rx
end Net
end JobChannel.HTTPS.Agent.Low
