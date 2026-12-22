import Harness.Proofs.NetBits
import Harness.Proofs.EthFold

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

def ipPC (n : Nat) : Word := if n = 0 then 0x2066a9 else 0x206690

theorem ipPairs (o : Ordinary r) (src : Available r k fp cp cfg f noneAt)
    (enough : 54 ≤ f.size)
    (n i : Nat) (sum : UInt32) (limit : i + 2*n = 34)
    (h : Reached r k root (ipPC n)) (si : R r k 6 = fp)
    (lo : 14 ≤ i) (idx : R r k 11 = BitVec.ofNat 64 i - 16)
    (acc : dword r k 0 = sum.toBitVec) :
    ∃ l, Reached r l root 0x2066a9 ∧ Trace r k l noneAt ∧ Pres r k l 11 ∧
      dword r l 0 = (csumAddPairs f i n sum).toBitVec := by
  induction n generalizing k i sum with
  | zero => exact ⟨k,h,.refl,fun _ _ _ _ => rfl,acc⟩
  | succ n ih =>
    have entry : Reached r k root 0x206690 := h
    have tr0 : Trace r k k noneAt := .refl
    have m1 := (src.read tr0).frame.half i (by omega)
    have s1 := op206690 o entry (a := here fp i)
      (by rw [si]; rw [idx,BitVec.shiftLeft_zero,BitVec.add_assoc,BitVec.sub_add_cancel]; rfl) m1.backed m1.val
    have tr1 := s1.trace
    have s2 := op206696 o s1.dest
    have tr2 := tr1.trans s2.trace
    have s3 := op20669a o s2.dest
    have tr3 := tr2.trans s3.trace
    have s4 := op20669d o s3.dest
    have tr4 := tr3.trans s4.trace
    have s5 := op20669f o s4.dest
    have tr5 := tr4.trans s5.trace
    obtain ⟨s6,g6⟩ := op2066a3 o s5.dest
    have tr6 := tr5.trans s6.trace
    have next : R r (k+5) 11 = BitVec.ofNat 64 (i+2) - 16 := by
      rw [s5.val, s4.other 11 (by decide), s3.other 11 (by decide), s2.other 11 (by decide), s1.other 11 (by decide), idx]
      rw [BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,
        BitVec.add_assoc,BitVec.add_comm (-16 : Word),←BitVec.add_assoc]
      rfl
    have test : cc (stage r (k+6)) 2 = decide (i+2 < 34) := by
      rw [cc,g6,cmpB,next,decide_eq_decide,BitVec.toNat_sub_of_le,
        nat64 _ (by omega)]
      · change i+2-16 < 18 ↔ _; omega
      · change 16 ≤ (BitVec.ofNat 64 (i+2)).toNat
        rw [nat64 _ (by omega)]; omega
    have s7 := Net.cond8 o s6.dest 2 0xe7 (decide (i+2 < 34)) test code2066a7 (by decide)
    have tr7 := tr6.trans s7.trace
    have pc' : Reached r (k+7) root (ipPC n) := by
      have e := s7.dest
      by_cases hn : n = 0
      · rw [show decide (i+2 < 34) = false from decide_eq_false (by omega)] at e
        rw [ipPC,ite_eq_left hn]
        exact e
      · rw [show decide (i+2 < 34) = true from decide_eq_true (by omega)] at e
        rw [ipPC,ite_eq_right hn]
        exact e
    have acc' : dword r (k+7) 0 = (sum + (loadBe16 f i).toUInt32).toBitVec := by
      unfold dword at acc ⊢
      rw [s7.regs 0, s6.regs 0, s5.other 0 (by decide), s4.val, s3.other 0 (by decide), s3.val, s2.other 0 (by decide), s2.val]
      rw [s1.other 0 (by decide), s1.val]
      simp only [narrow32,narrow16,BitVec.setWidth_eq,acc,swap]
      rfl
    have same : Pres r k (k+7) 11 := by
      intro j h0 h3 h11
      rw [s7.regs j, s6.regs j, s5.other j h11, s4.other j h0, s3.other j h3, s2.other j h3, s1.other j h3]
    obtain ⟨l,d,t,pr,z⟩ := ih (src.next tr7) (i+2) (sum+(loadBe16 f i).toUInt32)
      (by omega) pc' ((same 6 (by decide) (by decide) (by decide)).trans si) (by omega)
      (by rw [s7.regs,s6.regs,next]) acc'
    exact ⟨l,d,tr7.trans t,same.trans pr,z⟩

def tcpPC (n : Nat) : Word := if n = 0 then 0x206757 else 0x206739

theorem tcpPairs (o : Ordinary r) (src : Available r k fp cp cfg f noneAt)
    (fits : 34 + tcpCount f = f.size) (bound : f.size ≤ 1514)
    (n i : Nat) (sum : UInt32) (limit : i + 2*n = 2*(tcpCount f / 2))
    (h : Reached r k root (tcpPC n)) (si : R r k 6 = fp)
    (dx : R r k 2 = BitVec.ofNat 64 (tcpCount f))
    (cnt : dword r k 11 = BitVec.ofNat 32 (tcpCount f)) (idx : R r k 0 = BitVec.ofNat 64 i)
    (acc : dword r k 1 = sum.toBitVec) :
    ∃ l, Reached r l root 0x206757 ∧ Trace r k l noneAt ∧ R r l 4 = R r k 4 ∧ R r l 6 = fp ∧
      dword r l 11 = BitVec.ofNat 32 (tcpCount f) ∧ R r l 0 = BitVec.ofNat 64 (2*(tcpCount f / 2)) ∧
      dword r l 1 = (csumAddPairs f (34+i) n sum).toBitVec := by
  induction n generalizing k i sum with
  | zero => exact ⟨k,h,.refl,rfl,si,cnt,by rw [←limit]; exact idx,acc⟩
  | succ n ih =>
    have entry : Reached r k root 0x206739 := h
    have s1 := op206739 o entry
    have tr1 := s1.trace
    have m2 := (src.read tr1).frame.half (34+i) (by omega)
    have s2 := op20673c o s1.dest (a := here fp (34+i))
      (by rw [s1.other 6 (by decide), si]; rw [s1.other 0 (by decide),idx,BitVec.shiftLeft_zero,BitVec.add_assoc,BitVec.add_comm _ 34,here,BitVec.ofNat_add]; rfl) m2.backed m2.val
    have tr2 := tr1.trans s2.trace
    have s3 := op206741 o s2.dest
    have tr3 := tr2.trans s3.trace
    have s4 := op206745 o s3.dest
    have tr4 := tr3.trans s4.trace
    have s5 := op206748 o s4.dest
    have tr5 := tr4.trans s5.trace
    have s6 := op20674a o s5.dest
    have tr6 := tr5.trans s6.trace
    have s7 := op20674e o s6.dest
    have tr7 := tr6.trans s7.trace
    obtain ⟨s8,g8⟩ := op206752 o s7.dest
    have tr8 := tr7.trans s8.trace
    have test : cc (stage r (k+8)) 2 = decide (i+3 < tcpCount f) := by
      rw [cc,g8,cmpB]
      rw [s7.other 2 (by decide), s7.val, s6.other 2 (by decide), s6.other 7 (by decide), s5.other 2 (by decide), s5.other 7 (by decide), s4.other 2 (by decide), s4.other 7 (by decide)]
      rw [s3.other 2 (by decide), s3.other 7 (by decide), s2.other 2 (by decide), s2.other 7 (by decide), s1.other 2 (by decide), s1.val, idx, dx]
      rw [←show BitVec.ofNat 64 (i+3) = BitVec.ofNat 64 i + 3 by rw [BitVec.ofNat_add]; rfl,
        nat64 _ (by omega),nat64 _ (by omega)]
    have s9 := Net.cond8 o s8.dest 2 0xe2 (decide (i+3 < tcpCount f)) test code206755 (by decide)
    have tr9 := tr8.trans s9.trace
    have pc' : Reached r (k+9) root (tcpPC n) := by
      have e := s9.dest
      by_cases hn : n = 0
      · rw [show decide (i+3 < tcpCount f) = false from decide_eq_false (by omega)] at e
        rw [tcpPC,ite_eq_left hn]
        exact e
      · rw [show decide (i+3 < tcpCount f) = true from decide_eq_true (by omega)] at e
        rw [tcpPC,ite_eq_right hn]
        exact e
    have acc' : dword r (k+9) 1 = (sum + (loadBe16 f (34+i)).toUInt32).toBitVec := by
      unfold dword at acc ⊢
      rw [s9.regs 1, s8.regs 1, s7.other 1 (by decide), s6.other 1 (by decide), s5.val, s4.val, s4.other 1 (by decide), s3.val]
      rw [s3.other 1 (by decide), s2.val, s2.other 1 (by decide), s1.other 1 (by decide)]
      simp only [narrow32,narrow16,BitVec.setWidth_eq,acc,swap]
      rfl
    have si' : R r (k+9) 6 = fp := by
      rw [s9.regs 6, s8.regs 6, s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide)]
      rw [s1.other 6 (by decide), si]
    have dx' : R r (k+9) 2 = BitVec.ofNat 64 (tcpCount f) := by
      rw [s9.regs 2, s8.regs 2, s7.other 2 (by decide), s6.other 2 (by decide), s5.other 2 (by decide), s4.other 2 (by decide), s3.other 2 (by decide), s2.other 2 (by decide)]
      rw [s1.other 2 (by decide), dx]
    have cnt' : dword r (k+9) 11 = BitVec.ofNat 32 (tcpCount f) := by
      unfold dword at cnt ⊢
      rw [s9.regs 11, s8.regs 11, s7.other 11 (by decide), s6.other 11 (by decide), s5.other 11 (by decide), s4.other 11 (by decide), s3.other 11 (by decide), s2.other 11 (by decide)]
      rw [s1.other 11 (by decide), cnt]
    have idx' : R r (k+9) 0 = BitVec.ofNat 64 (i+2) := by
      rw [s9.regs 0, s8.regs 0, s7.other 0 (by decide), s6.val, s5.other 7 (by decide), s4.other 7 (by decide), s3.other 7 (by decide), s2.other 7 (by decide)]
      rw [s1.val, idx]
      rw [BitVec.ofNat_add]; rfl
    have ptr' : R r (k+9) 4 = R r k 4 := by
      rw [s9.regs 4, s8.regs 4, s7.other 4 (by decide), s6.other 4 (by decide), s5.other 4 (by decide), s4.other 4 (by decide), s3.other 4 (by decide), s2.other 4 (by decide)]
      rw [s1.other 4 (by decide)]
    obtain ⟨l,d,t,pr,g,y,v,z⟩ := ih (src.next tr9) (i+2) (sum+(loadBe16 f (34+i)).toUInt32)
      (by omega) pc' si' dx' cnt' idx' acc'
    rw [csumAddPairs,Nat.add_assoc 34 i]
    exact ⟨l,d,tr9.trans t,pr.trans ptr',g,y,v,z⟩

theorem tcpEnd (o : Ordinary r) (src : Available r k fp cp cfg f noneAt)
    (fits : 34 + tcpCount f = f.size) (bound : f.size ≤ 1514) (sum : UInt32)
    (h : Reached r k root 0x206757) (si : R r k 6 = fp)
    (cnt : dword r k 11 = BitVec.ofNat 32 (tcpCount f))
    (idx : R r k 0 = BitVec.ofNat 64 (2*(tcpCount f / 2)))
    (acc : dword r k 1 = (csumAddPairs f 34 (tcpCount f / 2) sum).toBitVec) :
    ∃ l, Reached r l root 0x206768 ∧ Trace r k l noneAt ∧ R r l 4 = R r k 4 ∧
      dword r l 1 = (csumAddBytes sum f 34 (tcpCount f)).toBitVec := by
  obtain ⟨s1,g1⟩ := op206757 o h
  have tr1 := s1.trace
  have check : cc (stage r (k+1)) 3 = decide (¬tcpCount f % 2 = 1) := by
    unfold dword at cnt
    rw [cc,g1,cmpAE,idx,truncNat,cnt,nat32 _ (by omega),nat32 _ (by omega),decide_eq_decide]
    omega
  by_cases odd : tcpCount f % 2 = 1
  case neg =>
    have s2 := Net.cond8 o s1.dest 3 0x0c true (by rw [check]; exact decide_eq_true odd) code20675a (by decide)
    refine ⟨_,s2.dest,tr1.trans s2.trace,by rw [s2.regs,s1.regs],?_⟩
    unfold dword csumAddBytes
    simp only [s2.regs,s1.regs,beq_iff_eq,ite_eq_right odd]
    exact acc
  have s2 := Net.cond8 o s1.dest 3 0x0c false (by rw [check]; simp [odd]) code20675a (by decide)
  have tr2 := tr1.trans s2.trace
  have s3 := op20675c o s2.dest
  have tr3 := tr2.trans s3.trace
  have m4 := (src.read tr3).frame.byte (34+2*(tcpCount f / 2)) (by omega)
  have s4 := op20675e o s3.dest (a := here fp (34+2*(tcpCount f / 2)))
    (by rw [s3.other 6 (by decide), s2.regs 6, s1.regs 6, si]; rw [s3.val,s2.regs,s1.regs,idx,truncNat,extendNat _ (by omega),
      BitVec.shiftLeft_zero,BitVec.add_assoc,BitVec.add_comm _ 34,here,BitVec.ofNat_add]; rfl) m4.backed m4.val
  have tr4 := tr3.trans s4.trace
  have s5 := op206763 o s4.dest
  have tr5 := tr4.trans s5.trace
  have s6 := op206766 o s5.dest
  have tr6 := tr5.trans s6.trace
  refine ⟨_,s6.dest,tr6,?_,?_⟩
  · rw [s6.other 4 (by decide), s5.other 4 (by decide), s4.other 4 (by decide), s3.other 4 (by decide), s2.regs 4, s1.regs 4]
  · unfold dword at acc ⊢
    rw [s6.val, s5.val, s5.other 1 (by decide), s4.val, s4.other 1 (by decide), s3.other 1 (by decide), s2.regs 1, s1.regs 1]
    simp only [narrow32,BitVec.setWidth_eq,acc,csumAddBytes,beq_iff_eq,ite_eq_left odd]
    rfl

end Egress
end Net
end JobChannel.HTTPS.Agent.Low
