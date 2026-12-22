import Harness.Proofs.NetBits
import Harness.Proofs.EthTailOps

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

def Pres (r : KernelRun) (k l : Nat) (d : BitVec 5 := 11) :=
  ∀ j, j ≠ 0 → j ≠ 3 → j ≠ d → R r l j = R r k j

variable {d : BitVec 5}
theorem Pres.trans (a : Pres r k l d) (b : Pres r l u d) : Pres r k u d :=
  fun j g h i => (b j g h i).trans (a j g h i)

theorem Pres.ptr (a : Pres r k l d) (ne : 4 ≠ d) : R r l 4 = R r k 4 :=
  a 4 (by decide) (by decide) ne

private theorem lo16 (x : Word) :
    (x.setWidth 16).setWidth 32 = x.setWidth 32 &&& 0xffff#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_and]
  change _ = x.toNat % 2^32 &&& (2^16 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem carryNat (x : B) : (carry x).toNat = x.toNat / 65536 + x.toNat % 65536 := by
  rw [carry,BitVec.toNat_add,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    BitVec.toNat_and]
  change (x.toNat / 2^16 + (x.toNat &&& (2^16-1))) % 2^32 = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have := x.isLt
  omega

private theorem carryId (x : B) (small : x.toNat ≤ 65535) : carry x = x := by
  apply BitVec.eq_of_toNat_eq
  rw [carryNat]; omega

private theorem carryBound (x : B) : (carry (carry x)).toNat ≤ 65535 := by
  have bound : (carry x).toNat ≤ 131070 := by
    rw [carryNat]
    have := x.isLt
    omega
  rw [carryNat]; omega

theorem foldedEq (sum : UInt32) :
    carry (carry sum.toBitVec) = 65535 ↔ csumFold sum = 0 := by
  rw [←foldedClear,folded,←BitVec.toNat_inj,←BitVec.toNat_inj (x := _ &&& _),
    BitVec.toNat_and,BitVec.toNat_not]
  let x := carry (carry sum.toBitVec)
  have cap : x.toNat ≤ 65535 := carryBound _
  change x.toNat = 65535 ↔ ((2^32-1-x.toNat) &&& (2^16-1)) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem ipRound (o : Ordinary r) (h : Reached r k root 0x2066b0) :
    Reached r (k+6) root (if 65535 < (carry (dword r k 0)).toNat then 0x2066b0 else 0x2066c4) ∧
    Trace r k (k+6) noneAt ∧ Pres r k (k+6) 11 ∧
    dword r (k+6) 0 = carry (dword r k 0) := by
  have s1 := op2066b0 o h
  have tr1 := s1.trace
  have s2 := op2066b3 o s1.dest
  have tr2 := tr1.trans s2.trace
  have s3 := op2066b7 o s2.dest
  have tr3 := tr2.trans s3.trace
  have s4 := op2066ba o s3.dest
  have tr4 := tr3.trans s4.trace
  obtain ⟨s5,g5⟩ := op2066bd o s4.dest
  have tr5 := tr4.trans s5.trace
  have val : dword r (k+4) 0 = carry (dword r k 0) := by
    unfold dword
    rw [s4.val, s3.val, s3.other 11 (by decide), s2.other 0 (by decide), s2.val, s1.other 0 (by decide), s1.val]
    simp only [narrow32,BitVec.setWidth_eq,lo16]
    rw [carry,BitVec.add_comm]
  have test : cc (stage r (k+5)) 7 = decide (65535 < (carry (dword r k 0)).toNat) := by
    rw [cc,g5,cmpA,←val]; rfl
  have s6 := Net.cond8 o s5.dest 7 0xec (decide (65535 < (carry (dword r k 0)).toNat)) test code2066c2 (by decide)
  refine ⟨?_,tr5.trans s6.trace,?_,?_⟩
  · have e := s6.dest
    by_cases good : 65535 < (carry (dword r k 0)).toNat
    · rw [decide_eq_true good] at e
      rw [ite_eq_left good]
      exact e
    · rw [decide_eq_false good] at e
      rw [ite_eq_right good]
      exact e
  · intro j h0 _ h11
    rw [s6.regs j, s5.regs j, s4.other j h0, s3.other j h0, s2.other j h11, s1.other j h11]
  · unfold dword
    rw [s6.regs,s5.regs]; exact val

theorem ipFold (o : Ordinary r) (h : Reached r k root 0x2066a9) :
    ∃ l, Reached r l root 0x2066c4 ∧ Trace r k l noneAt ∧ Pres r k l 11 ∧
      dword r l 0 = carry (carry (dword r k 0)) := by
  obtain ⟨s1,g1⟩ := op2066a9 o h
  have test : cc (stage r (k+1)) 2 = decide ((dword r k 0).toNat ≤ 65535) := by
    rw [cc,g1,cmpB,decide_eq_decide]
    change (dword r k 0).toNat < 65536 ↔ _
    omega
  by_cases small : (dword r k 0).toNat ≤ 65535
  · have s2 := Net.cond8 o s1.dest 2 0x14 true (by rw [test]; exact decide_eq_true small) code2066ae (by decide)
    refine ⟨_,s2.dest,s1.trace.trans s2.trace,?_,?_⟩
    · intro j _ _ _
      rw [s2.regs j, s1.regs j]
    · rw [carryId _ small,carryId _ small]
      unfold dword
      rw [s2.regs,s1.regs]
  have s2 := Net.cond8 o s1.dest 2 0x14 false (by rw [test]; exact decide_eq_false small) code2066ae (by decide)
  have same : Pres r k (k+2) 11 := by
    intro j _ _ _
    rw [s2.regs j, s1.regs j]
  have eq : dword r (k+2) 0 = dword r k 0 := by unfold dword; rw [s2.regs,s1.regs]
  obtain ⟨e,t,p,v⟩ := ipRound o s2.dest
  rw [eq] at e v
  have tr := (s1.trace.trans s2.trace).trans t
  by_cases more : 65535 < (carry (dword r k 0)).toNat
  · rw [ite_eq_left more] at e
    obtain ⟨e',t',p',v'⟩ := ipRound o e
    rw [v,ite_eq_right (Nat.not_lt.mpr (carryBound _))] at e'
    exact ⟨_,e',tr.trans t',(same.trans p).trans p',by rw [v',v]⟩
  rw [ite_eq_right more] at e
  exact ⟨_,e,tr,same.trans p,by rw [v,carryId _ (Nat.le_of_not_lt more)]⟩

private theorem tcpRound (o : Ordinary r) (h : Reached r k root 0x206770) :
    Reached r (k+6) root (if 65535 < (carry (dword r k 1)).toNat then 0x206770 else 0x206782) ∧
    Trace r k (k+6) noneAt ∧ Pres r k (k+6) 1 ∧
    dword r (k+6) 1 = carry (dword r k 1) := by
  have s1 := op206770 o h
  have tr1 := s1.trace
  have s2 := op206772 o s1.dest
  have tr2 := tr1.trans s2.trace
  have s3 := op206775 o s2.dest
  have tr3 := tr2.trans s3.trace
  have s4 := op206778 o s3.dest
  have tr4 := tr3.trans s4.trace
  obtain ⟨s5,g5⟩ := op20677a o s4.dest
  have tr5 := tr4.trans s5.trace
  have val : dword r (k+4) 1 = carry (dword r k 1) := by
    unfold dword
    rw [s4.val, s3.other 0 (by decide), s3.val, s2.val, s2.other 1 (by decide), s1.val, s1.other 1 (by decide)]
    simp only [narrow32,BitVec.setWidth_eq,lo16]
    rw [carry,BitVec.add_comm]
  have test : cc (stage r (k+5)) 7 = decide (65535 < (carry (dword r k 1)).toNat) := by
    rw [cc,g5,cmpA,←val]; rfl
  have s6 := Net.cond8 o s5.dest 7 0xee (decide (65535 < (carry (dword r k 1)).toNat)) test code206780 (by decide)
  refine ⟨?_,tr5.trans s6.trace,?_,?_⟩
  · have e := s6.dest
    by_cases good : 65535 < (carry (dword r k 1)).toNat
    · rw [decide_eq_true good] at e
      rw [ite_eq_left good]
      exact e
    · rw [decide_eq_false good] at e
      rw [ite_eq_right good]
      exact e
  · intro j h0 _ h1
    rw [s6.regs j, s5.regs j, s4.other j h1, s3.other j h1, s2.other j h0, s1.other j h0]
  · unfold dword
    rw [s6.regs,s5.regs]; exact val

theorem tcpFold (o : Ordinary r) (h : Reached r k root 0x206768) :
    ∃ l, Reached r l root 0x206782 ∧ Trace r k l noneAt ∧ Pres r k l 1 ∧
      dword r l 1 = carry (carry (dword r k 1)) := by
  obtain ⟨s1,g1⟩ := op206768 o h
  have test : cc (stage r (k+1)) 2 = decide ((dword r k 1).toNat ≤ 65535) := by
    rw [cc,g1,cmpB,decide_eq_decide]
    change (dword r k 1).toNat < 65536 ↔ _
    omega
  by_cases small : (dword r k 1).toNat ≤ 65535
  · have s2 := Net.cond8 o s1.dest 2 0x12 true (by rw [test]; exact decide_eq_true small) code20676e (by decide)
    refine ⟨_,s2.dest,s1.trace.trans s2.trace,?_,?_⟩
    · intro j _ _ _
      rw [s2.regs j, s1.regs j]
    · rw [carryId _ small,carryId _ small]
      unfold dword
      rw [s2.regs,s1.regs]
  have s2 := Net.cond8 o s1.dest 2 0x12 false (by rw [test]; exact decide_eq_false small) code20676e (by decide)
  have same : Pres r k (k+2) 1 := by
    intro j _ _ _
    rw [s2.regs j, s1.regs j]
  have eq : dword r (k+2) 1 = dword r k 1 := by unfold dword; rw [s2.regs,s1.regs]
  obtain ⟨e,t,p,v⟩ := tcpRound o s2.dest
  rw [eq] at e v
  have tr := (s1.trace.trans s2.trace).trans t
  by_cases more : 65535 < (carry (dword r k 1)).toNat
  · rw [ite_eq_left more] at e
    obtain ⟨e',t',p',v'⟩ := tcpRound o e
    rw [v,ite_eq_right (Nat.not_lt.mpr (carryBound _))] at e'
    exact ⟨_,e',tr.trans t',(same.trans p).trans p',by rw [v',v]⟩
  rw [ite_eq_right more] at e
  exact ⟨_,e,tr,same.trans p,by rw [v,carryId _ (Nat.le_of_not_lt more)]⟩

end Egress
end Net
end JobChannel.HTTPS.Agent.Low
