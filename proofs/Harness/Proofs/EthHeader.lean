import Harness.Proofs.NetBits
import Harness.Proofs.EthMac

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

private theorem frag (a b : UInt8) :
    (((a.toBitVec.setWidth 32 &&& 0x3f) <<< 8).setWidth 16 ||| b.toBitVec.setWidth 16) =
      ((((a.toBitVec.setWidth 16 <<< 8) ||| b.toBitVec.setWidth 16) &&& 0x3fff)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private theorem ipv4 (f : ByteArray) (i : Nat) :
    (oct f (i+3)).toBitVec.setWidth 32 ||| ((oct f (i+2)).toBitVec.setWidth 32 <<< 8 |||
      ((oct f (i+1)).toBitVec.setWidth 32 <<< 16 ||| (oct f i).toBitVec.setWidth 32 <<< 24)) =
        (loadBe32 f i).toBitVec := by
  rw [BitVec.or_comm,BitVec.or_comm ((oct f (i+2)).toBitVec.setWidth 32 <<< 8),
    BitVec.or_comm ((oct f (i+1)).toBitVec.setWidth 32 <<< 16)]
  rfl

private theorem total (n : UInt16) :
    ((n.toBitVec.setWidth 64 + 14).setWidth 32).setWidth 64 = BitVec.ofNat 64 (14+n.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_add,UInt16.toNat_toBitVec]
  have := n.toNat_lt
  change (((n.toNat % 2^64 + 14) % 2^64) % 2^32) % 2^64 = _
  omega

theorem test5 (o : Ordinary r) (h : Reached r k root 0x2065b7)
    (src : Available r k fp cp cfg f noneAt) (enough : 54 ≤ f.size)
    (ptr : R r k 4 = sp)
    (si : R r k 6 = fp)
    (di : R r k 7 = cp)
    (len : R r k 2 = BitVec.ofNat 64 f.size)
    : Denied r k root sp cfg f ∨
    (Reached r (k+7) root 0x2065d7 ∧ Trace r k (k+7) noneAt ∧
      R r (k+7) 4 = sp ∧
      R r (k+7) 6 = fp ∧
      R r (k+7) 7 = cp ∧
      R r (k+7) 2 = BitVec.ofNat 64 f.size ∧
      loadBe16 f 12 = 0x0800 ∧ oct f 14 = 0x45) := by
  have tr0 : Trace r k k noneAt := .refl
  have m1 := (src.read tr0).frame.half 12 (by omega)
  have s1 := op2065b7 o h (a := here fp 12)
    (by rw [si] <;> rfl) m1.backed m1.val
  have tr1 := s1.trace
  have s2 := op2065bb o s1.dest
  have tr2 := tr1.trans s2.trace
  have s3 := op2065bf o s2.dest
  have tr3 := tr2.trans s3.trace
  obtain ⟨s4,g4⟩ := op2065c2 o s3.dest
  have tr4 := tr3.trans s4.trace
  have c5 : cc (stage r (k+4)) 5 = decide (¬ (loadBe16 f 12 = 0x0800)) := by
    rw [cc,g4,cmpNE]
    rw [s3.val, s2.val, s1.val]
    simp only [narrow32,narrow16,BitVec.setWidth_eq,swap]
    rw [decide_eq_decide]
    exact not_congr ((UInt32.toBitVec_inj (a := (loadBe16 f 12).toUInt32)
      (b := (0x800 : UInt16).toUInt32)).trans UInt16.toUInt32_inj)
  by_cases ok5 : loadBe16 f 12 = 0x0800
  case neg =>
    have bad := ok5
    have s5 := Net.cond32 o s4.dest 5 0x0000011b true (by rw [c5]; exact decide_eq_true bad) code2065c7 (by decide)
    have tr5 := tr4.trans s5.trace
    refine .inl (deny o s5.dest tr5 ?_ (Bool.eq_false_iff.mpr fun ok => bad ((allowedEgressFrame_spec ok).2.2.2.2.1)))
    rw [s5.regs 4, s4.regs 4, s3.other 4 (by decide), s2.other 4 (by decide), s1.other 4 (by decide), ptr]
  have s5 := Net.cond32 o s4.dest 5 0x0000011b false (by rw [c5]; exact decide_eq_false (fun no => no ok5)) code2065c7 (by decide)
  have tr5 := tr4.trans s5.trace
  have m6 := (src.read tr5).frame.byte 14 (by omega)
  obtain ⟨s6,g6⟩ := op2065cd o s5.dest (a := here fp 14)
    (by rw [s5.regs 6, s4.regs 6, s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m6.backed m6.val
  have tr6 := tr5.trans s6.trace
  have c6 : cc (stage r (k+6)) 5 = decide (¬ (oct f 14 = 0x45)) := by
    rw [cc,g6,cmpNE]
    rw [decide_eq_decide]
    exact not_congr UInt8.toBitVec_inj
  by_cases ok6 : oct f 14 = 0x45
  case neg =>
    have bad := ok6
    have s7 := Net.cond32 o s6.dest 5 0x00000111 true (by rw [c6]; exact decide_eq_true bad) code2065d1 (by decide)
    have tr7 := tr6.trans s7.trace
    refine .inl (deny o s7.dest tr7 ?_ (Bool.eq_false_iff.mpr fun ok => bad ((allowedEgressFrame_spec ok).2.2.2.2.2.1)))
    rw [s7.regs 4, s6.regs 4, s5.regs 4, s4.regs 4, s3.other 4 (by decide), s2.other 4 (by decide), s1.other 4 (by decide), ptr]
  have s7 := Net.cond32 o s6.dest 5 0x00000111 false (by rw [c6]; exact decide_eq_false (fun no => no ok6)) code2065d1 (by decide)
  have tr7 := tr6.trans s7.trace
  refine .inr ⟨s7.dest,tr7,?_,?_,?_,?_,ok5,ok6⟩
  · rw [s7.regs 4, s6.regs 4, s5.regs 4, s4.regs 4, s3.other 4 (by decide), s2.other 4 (by decide), s1.other 4 (by decide), ptr]
  · rw [s7.regs 6, s6.regs 6, s5.regs 6, s4.regs 6, s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si]
  · rw [s7.regs 7, s6.regs 7, s5.regs 7, s4.regs 7, s3.other 7 (by decide), s2.other 7 (by decide), s1.other 7 (by decide), di]
  · rw [s7.regs 2, s6.regs 2, s5.regs 2, s4.regs 2, s3.other 2 (by decide), s2.other 2 (by decide), s1.other 2 (by decide), len]

theorem test7 (bound : f.size ≤ 1514) (o : Ordinary r) (h : Reached r k root 0x2065d7)
    (src : Available r k fp cp cfg f noneAt) (enough : 54 ≤ f.size)
    (ptr : R r k 4 = sp)
    (si : R r k 6 = fp)
    (di : R r k 7 = cp)
    (len : R r k 2 = BitVec.ofNat 64 f.size)
    : Denied r k root sp cfg f ∨
    (Reached r (k+9) root 0x2065fb ∧ Trace r k (k+9) noneAt ∧
      R r (k+9) 4 = sp ∧
      R r (k+9) 6 = fp ∧
      R r (k+9) 7 = cp ∧
      R r (k+9) 1 = (loadBe16 f 16).toBitVec.setWidth 64 ∧
      40 ≤ (loadBe16 f 16).toNat ∧ 14 + (loadBe16 f 16).toNat = f.size) := by
  have tr0 : Trace r k k noneAt := .refl
  have m1 := (src.read tr0).frame.half 16 (by omega)
  have s1 := op2065d7 o h (a := here fp 16)
    (by rw [si] <;> rfl) m1.backed m1.val
  have tr1 := s1.trace
  have s2 := op2065db o s1.dest
  have tr2 := tr1.trans s2.trace
  have s3 := op2065df o s2.dest
  have tr3 := tr2.trans s3.trace
  obtain ⟨s4,g4⟩ := op2065e1 o s3.dest
  have tr4 := tr3.trans s4.trace
  have c7 : cc (stage r (k+4)) 2 = decide (¬ (40 ≤ (loadBe16 f 16).toNat)) := by
    rw [cc,g4,cmpB]
    rw [s3.other 1 (by decide), s2.val, s1.val]
    simp only [narrow16,BitVec.setWidth_eq,swap]
    rw [decide_eq_decide,UInt16.toNat_toBitVec]
    change (loadBe16 f 16).toNat < 40 ↔ _
    omega
  by_cases ok7 : 40 ≤ (loadBe16 f 16).toNat
  case neg =>
    have bad := ok7
    have s5 := Net.cond32 o s4.dest 2 0x000000ff true (by rw [c7]; exact decide_eq_true bad) code2065e5 (by decide)
    have tr5 := tr4.trans s5.trace
    refine .inl ⟨_,tr5,s5.dest,?_,?_,(Bool.eq_false_iff.mpr fun ok => bad ((allowedEgressFrame_spec ok).2.2.2.2.2.2.1))⟩
    · rw [s5.regs 4, s4.regs 4, s3.other 4 (by decide), s2.other 4 (by decide), s1.other 4 (by decide), ptr]
    · rw [s5.regs 0, s4.regs 0, s3.val]
  have s5 := Net.cond32 o s4.dest 2 0x000000ff false (by rw [c7]; exact decide_eq_false (fun no => no ok7)) code2065e5 (by decide)
  have tr5 := tr4.trans s5.trace
  have s6 := op2065eb o s5.dest
  have tr6 := tr5.trans s6.trace
  have s7 := op2065ee o s6.dest
  have tr7 := tr6.trans s7.trace
  obtain ⟨s8,g8⟩ := op2065f2 o s7.dest
  have tr8 := tr7.trans s8.trace
  have c8 : cc (stage r (k+8)) 5 = decide (¬ (14 + (loadBe16 f 16).toNat = f.size)) := by
    rw [cc,g8,cmpNE]
    rw [s7.other 2 (by decide), s7.val, s6.val, s6.other 2 (by decide), s5.regs 1, s5.regs 2, s4.regs 1, s4.regs 2]
    rw [s3.other 1 (by decide), s3.other 2 (by decide), s2.val, s2.other 2 (by decide), s1.val, s1.other 2 (by decide), len]
    simp only [narrow16,BitVec.setWidth_eq,swap,total]
    rw [decide_eq_decide]
    apply not_congr
    rw [←BitVec.toNat_inj,nat64 _ (by have := (loadBe16 f 16).toNat_lt; omega),
      nat64 _ (by omega)]
  by_cases ok8 : 14 + (loadBe16 f 16).toNat = f.size
  case neg =>
    have bad := ok8
    have s9 := Net.cond32 o s8.dest 5 0x000000ef true (by rw [c8]; exact decide_eq_true bad) code2065f5 (by decide)
    have tr9 := tr8.trans s9.trace
    refine .inl ⟨_,tr9,s9.dest,?_,?_,(Bool.eq_false_iff.mpr fun ok => bad ((allowedEgressFrame_spec ok).2.2.2.2.2.2.2.1))⟩
    · rw [s9.regs 4, s8.regs 4, s7.other 4 (by decide), s6.other 4 (by decide), s5.regs 4, s4.regs 4, s3.other 4 (by decide), s2.other 4 (by decide)]
      rw [s1.other 4 (by decide), ptr]
    · rw [s9.regs 0, s8.regs 0, s7.other 0 (by decide), s6.other 0 (by decide), s5.regs 0, s4.regs 0, s3.val]
  have s9 := Net.cond32 o s8.dest 5 0x000000ef false (by rw [c8]; exact decide_eq_false (fun no => no ok8)) code2065f5 (by decide)
  have tr9 := tr8.trans s9.trace
  refine .inr ⟨s9.dest,tr9,?_,?_,?_,?_,ok7,ok8⟩
  · rw [s9.regs 4, s8.regs 4, s7.other 4 (by decide), s6.other 4 (by decide), s5.regs 4, s4.regs 4, s3.other 4 (by decide), s2.other 4 (by decide)]
    rw [s1.other 4 (by decide), ptr]
  · rw [s9.regs 6, s8.regs 6, s7.other 6 (by decide), s6.other 6 (by decide), s5.regs 6, s4.regs 6, s3.other 6 (by decide), s2.other 6 (by decide)]
    rw [s1.other 6 (by decide), si]
  · rw [s9.regs 7, s8.regs 7, s7.other 7 (by decide), s6.other 7 (by decide), s5.regs 7, s4.regs 7, s3.other 7 (by decide), s2.other 7 (by decide)]
    rw [s1.other 7 (by decide), di]
  · rw [s9.regs 1, s8.regs 1, s7.other 1 (by decide), s6.val, s5.regs 1, s4.regs 1, s3.other 1 (by decide), s2.val]
    rw [s1.val]
    simp only [narrow16,BitVec.setWidth_eq,swap]

theorem test9 (o : Ordinary r) (h : Reached r k root 0x2065fb)
    (src : Available r k fp cp cfg f noneAt) (enough : 54 ≤ f.size)
    (ptr : R r k 4 = sp)
    (si : R r k 6 = fp)
    (di : R r k 7 = cp)
    (cx : R r k 1 = (loadBe16 f 16).toBitVec.setWidth 64)
    : Denied r k root sp cfg f ∨
    (Reached r (k+8) root 0x20661c ∧ Trace r k (k+8) noneAt ∧
      R r (k+8) 4 = sp ∧
      R r (k+8) 6 = fp ∧
      R r (k+8) 7 = cp ∧
      R r (k+8) 1 = (loadBe16 f 16).toBitVec.setWidth 64 ∧
      loadBe16 f 20 &&& 0x3fff = 0 ∧ oct f 23 = 6) := by
  have tr0 : Trace r k k noneAt := .refl
  have m1 := (src.read tr0).frame.byte 20 (by omega)
  have s1 := op2065fb o h (a := here fp 20)
    (by rw [si] <;> rfl) m1.backed m1.val
  have tr1 := s1.trace
  have m2 := (src.read tr1).frame.byte 21 (by omega)
  have s2 := op2065ff o s1.dest (a := here fp 21)
    (by rw [s1.other 6 (by decide), si] <;> rfl) m2.backed m2.val
  have tr2 := tr1.trans s2.trace
  have s3 := op206603 o s2.dest
  have tr3 := tr2.trans s3.trace
  have s4 := op206606 o s3.dest
  have tr4 := tr3.trans s4.trace
  obtain ⟨s5,g5⟩ := op206609 o s4.dest
  have tr5 := tr4.trans s5.trace
  have c9 : cc (stage r (k+5)) 5 = decide (¬ (loadBe16 f 20 &&& 0x3fff = 0)) := by
    rw [cc,condHolds_5,←condHolds_4,←cc,g5]
    rw [s4.val, s4.other 2 (by decide), s3.val, s3.other 2 (by decide), s2.other 0 (by decide), s2.val, s1.val]
    simp only [narrow32,narrow16,BitVec.setWidth_eq,frag]
    rw [Bool.eq_iff_iff,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    exact not_congr UInt16.toBitVec_inj
  by_cases ok9 : loadBe16 f 20 &&& 0x3fff = 0
  case neg =>
    have bad := ok9
    have s6 := Net.cond32 o s5.dest 5 0x000000d6 true (by rw [c9]; exact decide_eq_true bad) code20660c (by decide)
    have tr6 := tr5.trans s6.trace
    refine .inl (deny o s6.dest tr6 ?_ (Bool.eq_false_iff.mpr fun ok => bad ((allowedEgressFrame_spec ok).2.2.2.2.2.2.2.2.1)))
    rw [s6.regs 4, s5.other 4 (by decide), s4.other 4 (by decide), s3.other 4 (by decide), s2.other 4 (by decide), s1.other 4 (by decide), ptr]
  have s6 := Net.cond32 o s5.dest 5 0x000000d6 false (by rw [c9]; exact decide_eq_false (fun no => no ok9)) code20660c (by decide)
  have tr6 := tr5.trans s6.trace
  have m7 := (src.read tr6).frame.byte 23 (by omega)
  obtain ⟨s7,g7⟩ := op206612 o s6.dest (a := here fp 23)
    (by rw [s6.regs 6, s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m7.backed m7.val
  have tr7 := tr6.trans s7.trace
  have c10 : cc (stage r (k+7)) 5 = decide (¬ (oct f 23 = 6)) := by
    rw [cc,g7,cmpNE]
    rw [decide_eq_decide]
    exact not_congr UInt8.toBitVec_inj
  by_cases ok10 : oct f 23 = 6
  case neg =>
    have bad := ok10
    have s8 := Net.cond32 o s7.dest 5 0x000000cc true (by rw [c10]; exact decide_eq_true bad) code206616 (by decide)
    have tr8 := tr7.trans s8.trace
    refine .inl (deny o s8.dest tr8 ?_ (Bool.eq_false_iff.mpr fun ok => bad ((allowedEgressFrame_spec ok).2.2.2.2.2.2.2.2.2.1)))
    rw [s8.regs 4, s7.regs 4, s6.regs 4, s5.other 4 (by decide), s4.other 4 (by decide), s3.other 4 (by decide), s2.other 4 (by decide), s1.other 4 (by decide)]
    rw [ptr]
  have s8 := Net.cond32 o s7.dest 5 0x000000cc false (by rw [c10]; exact decide_eq_false (fun no => no ok10)) code206616 (by decide)
  have tr8 := tr7.trans s8.trace
  refine .inr ⟨s8.dest,tr8,?_,?_,?_,?_,ok9,ok10⟩
  · rw [s8.regs 4, s7.regs 4, s6.regs 4, s5.other 4 (by decide), s4.other 4 (by decide), s3.other 4 (by decide), s2.other 4 (by decide), s1.other 4 (by decide)]
    rw [ptr]
  · rw [s8.regs 6, s7.regs 6, s6.regs 6, s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide)]
    rw [si]
  · rw [s8.regs 7, s7.regs 7, s6.regs 7, s5.other 7 (by decide), s4.other 7 (by decide), s3.other 7 (by decide), s2.other 7 (by decide), s1.other 7 (by decide)]
    rw [di]
  · rw [s8.regs 1, s7.regs 1, s6.regs 1, s5.other 1 (by decide), s4.other 1 (by decide), s3.other 1 (by decide), s2.other 1 (by decide), s1.other 1 (by decide)]
    rw [cx]

theorem test11 (o : Ordinary r) (h : Reached r k root 0x20661c)
    (src : Available r k fp cp cfg f noneAt) (enough : 54 ≤ f.size)
    (ptr : R r k 4 = sp)
    (si : R r k 6 = fp)
    (di : R r k 7 = cp)
    (cx : R r k 1 = (loadBe16 f 16).toBitVec.setWidth 64)
    : Denied r k root sp cfg f ∨
    (Reached r (k+14) root 0x206650 ∧ Trace r k (k+14) noneAt ∧
      R r (k+14) 4 = sp ∧
      R r (k+14) 6 = fp ∧
      R r (k+14) 7 = cp ∧
      R r (k+14) 1 = (loadBe16 f 16).toBitVec.setWidth 64 ∧
      R r (k+14) 2 = (oct f 26).toBitVec.setWidth 64 ∧
      R r (k+14) 9 = (oct f 27).toBitVec.setWidth 64 ∧
      loadBe32 f 26 = cfg.localIpBe) := by
  have tr0 : Trace r k k noneAt := .refl
  have m1 := (src.read tr0).frame.byte 26 (by omega)
  have s1 := op20661c o h (a := here fp 26)
    (by rw [si] <;> rfl) m1.backed m1.val
  have tr1 := s1.trace
  have s2 := op206620 o s1.dest
  have tr2 := tr1.trans s2.trace
  have s3 := op206622 o s2.dest
  have tr3 := tr2.trans s3.trace
  have m4 := (src.read tr3).frame.byte 27 (by omega)
  have s4 := op206625 o s3.dest (a := here fp 27)
    (by rw [s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m4.backed m4.val
  have tr4 := tr3.trans s4.trace
  have s5 := op20662a o s4.dest
  have tr5 := tr4.trans s5.trace
  have s6 := op20662d o s5.dest
  have tr6 := tr5.trans s6.trace
  have s7 := op206631 o s6.dest
  have tr7 := tr6.trans s7.trace
  have m8 := (src.read tr7).frame.byte 28 (by omega)
  have s8 := op206634 o s7.dest (a := here fp 28)
    (by rw [s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m8.backed m8.val
  have tr8 := tr7.trans s8.trace
  have s9 := op206638 o s8.dest
  have tr9 := tr8.trans s9.trace
  have s10 := op20663b o s9.dest
  have tr10 := tr9.trans s10.trace
  have m11 := (src.read tr10).frame.byte 29 (by omega)
  have s11 := op20663e o s10.dest (a := here fp 29)
    (by rw [s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide)]
        rw [s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m11.backed m11.val
  have tr11 := tr10.trans s11.trace
  have s12 := op206643 o s11.dest
  have tr12 := tr11.trans s12.trace
  have m13 := (src.read tr12).localIp
  obtain ⟨s13,g13⟩ := op206646 o s12.dest (a := cp+12)
    (by rw [s12.other 7 (by decide), s11.other 7 (by decide), s10.other 7 (by decide), s9.other 7 (by decide), s8.other 7 (by decide), s7.other 7 (by decide), s6.other 7 (by decide), s5.other 7 (by decide)]
        rw [s4.other 7 (by decide), s3.other 7 (by decide), s2.other 7 (by decide), s1.other 7 (by decide), di] <;> rfl) m13.backed m13.val
  have tr13 := tr12.trans s13.trace
  have c11 : cc (stage r (k+13)) 5 = decide (¬ (loadBe32 f 26 = cfg.localIpBe)) := by
    rw [cc,g13,cmpNE]
    rw [s12.val, s11.other 0 (by decide), s11.val, s10.val, s9.val, s9.other 8 (by decide), s8.val, s8.other 8 (by decide)]
    rw [s7.val, s6.other 0 (by decide), s6.val, s5.other 0 (by decide), s5.val, s4.other 0 (by decide), s4.val, s3.val]
    rw [s2.val, s1.val]
    simp only [narrow32,BitVec.setWidth_eq]
    rw [ipv4 f 26,decide_eq_decide]
    exact not_congr UInt32.toBitVec_inj
  by_cases ok11 : loadBe32 f 26 = cfg.localIpBe
  case neg =>
    have bad := ok11
    have s14 := Net.cond32 o s13.dest 5 0x00000098 true (by rw [c11]; exact decide_eq_true bad) code20664a (by decide)
    have tr14 := tr13.trans s14.trace
    refine .inl (deny o s14.dest tr14 ?_ (Bool.eq_false_iff.mpr fun ok => bad ((allowedEgressFrame_spec ok).2.2.2.2.2.2.2.2.2.2.1)))
    rw [s14.regs 4, s13.regs 4, s12.other 4 (by decide), s11.other 4 (by decide), s10.other 4 (by decide), s9.other 4 (by decide), s8.other 4 (by decide), s7.other 4 (by decide)]
    rw [s6.other 4 (by decide), s5.other 4 (by decide), s4.other 4 (by decide), s3.other 4 (by decide), s2.other 4 (by decide), s1.other 4 (by decide), ptr]
  have s14 := Net.cond32 o s13.dest 5 0x00000098 false (by rw [c11]; exact decide_eq_false (fun no => no ok11)) code20664a (by decide)
  have tr14 := tr13.trans s14.trace
  refine .inr ⟨s14.dest,tr14,?_,?_,?_,?_,?_,?_,ok11⟩
  · rw [s14.regs 4, s13.regs 4, s12.other 4 (by decide), s11.other 4 (by decide), s10.other 4 (by decide), s9.other 4 (by decide), s8.other 4 (by decide), s7.other 4 (by decide)]
    rw [s6.other 4 (by decide), s5.other 4 (by decide), s4.other 4 (by decide), s3.other 4 (by decide), s2.other 4 (by decide), s1.other 4 (by decide), ptr]
  · rw [s14.regs 6, s13.regs 6, s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide)]
    rw [s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si]
  · rw [s14.regs 7, s13.regs 7, s12.other 7 (by decide), s11.other 7 (by decide), s10.other 7 (by decide), s9.other 7 (by decide), s8.other 7 (by decide), s7.other 7 (by decide)]
    rw [s6.other 7 (by decide), s5.other 7 (by decide), s4.other 7 (by decide), s3.other 7 (by decide), s2.other 7 (by decide), s1.other 7 (by decide), di]
  · rw [s14.regs 1, s13.regs 1, s12.other 1 (by decide), s11.other 1 (by decide), s10.other 1 (by decide), s9.other 1 (by decide), s8.other 1 (by decide), s7.other 1 (by decide)]
    rw [s6.other 1 (by decide), s5.other 1 (by decide), s4.other 1 (by decide), s3.other 1 (by decide), s2.other 1 (by decide), s1.other 1 (by decide), cx]
  · rw [s14.regs 2, s13.regs 2, s12.other 2 (by decide), s11.other 2 (by decide), s10.other 2 (by decide), s9.other 2 (by decide), s8.other 2 (by decide), s7.other 2 (by decide)]
    rw [s6.other 2 (by decide), s5.other 2 (by decide), s4.other 2 (by decide), s3.other 2 (by decide), s2.other 2 (by decide), s1.val]
  · rw [s14.regs 9, s13.regs 9, s12.other 9 (by decide), s11.other 9 (by decide), s10.other 9 (by decide), s9.other 9 (by decide), s8.other 9 (by decide), s7.other 9 (by decide)]
    rw [s6.other 9 (by decide), s5.other 9 (by decide), s4.val]

theorem test12 (o : Ordinary r) (h : Reached r k root 0x206650)
    (src : Available r k fp cp cfg f noneAt) (enough : 54 ≤ f.size)
    (ptr : R r k 4 = sp)
    (si : R r k 6 = fp)
    (di : R r k 7 = cp)
    (cx : R r k 1 = (loadBe16 f 16).toBitVec.setWidth 64)
    (len : R r k 2 = (oct f 26).toBitVec.setWidth 64)
    (r9 : R r k 9 = (oct f 27).toBitVec.setWidth 64)
    : Denied r k root sp cfg f ∨
    (Reached r (k+15) root 0x206684 ∧ Trace r k (k+15) noneAt ∧
      R r (k+15) 4 = sp ∧
      R r (k+15) 6 = fp ∧
      R r (k+15) 7 = cp ∧
      R r (k+15) 1 = (loadBe16 f 16).toBitVec.setWidth 64 ∧
      R r (k+15) 2 = (oct f 26).toBitVec.setWidth 64 ∧
      R r (k+15) 9 = (oct f 27).toBitVec.setWidth 64 ∧
      R r (k+15) 8 = (oct f 30).toBitVec.setWidth 64 ∧
      R r (k+15) 10 = (oct f 31).toBitVec.setWidth 64 ∧
      R r (k+15) 0 = 0 ∧
      loadBe32 f 30 = cfg.providerIpBe) := by
  have tr0 : Trace r k k noneAt := .refl
  have m1 := (src.read tr0).frame.byte 30 (by omega)
  have s1 := op206650 o h (a := here fp 30)
    (by rw [si] <;> rfl) m1.backed m1.val
  have tr1 := s1.trace
  have s2 := op206655 o s1.dest
  have tr2 := tr1.trans s2.trace
  have s3 := op206658 o s2.dest
  have tr3 := tr2.trans s3.trace
  have m4 := (src.read tr3).frame.byte 31 (by omega)
  have s4 := op20665b o s3.dest (a := here fp 31)
    (by rw [s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m4.backed m4.val
  have tr4 := tr3.trans s4.trace
  have s5 := op206660 o s4.dest
  have tr5 := tr4.trans s5.trace
  have s6 := op206663 o s5.dest
  have tr6 := tr5.trans s6.trace
  have s7 := op206667 o s6.dest
  have tr7 := tr6.trans s7.trace
  have m8 := (src.read tr7).frame.byte 32 (by omega)
  have s8 := op20666a o s7.dest (a := here fp 32)
    (by rw [s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m8.backed m8.val
  have tr8 := tr7.trans s8.trace
  have s9 := op20666e o s8.dest
  have tr9 := tr8.trans s9.trace
  have s10 := op206671 o s9.dest
  have tr10 := tr9.trans s10.trace
  have m11 := (src.read tr10).frame.byte 33 (by omega)
  have s11 := op206674 o s10.dest (a := here fp 33)
    (by rw [s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide)]
        rw [s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m11.backed m11.val
  have tr11 := tr10.trans s11.trace
  have s12 := op206679 o s11.dest
  have tr12 := tr11.trans s12.trace
  have s13 := op20667c o s12.dest
  have tr13 := tr12.trans s13.trace
  have m14 := (src.read tr13).provider
  obtain ⟨s14,g14⟩ := op20667e o s13.dest (a := cp+16)
    (by rw [s13.other 7 (by decide), s12.other 7 (by decide), s11.other 7 (by decide), s10.other 7 (by decide), s9.other 7 (by decide), s8.other 7 (by decide), s7.other 7 (by decide), s6.other 7 (by decide)]
        rw [s5.other 7 (by decide), s4.other 7 (by decide), s3.other 7 (by decide), s2.other 7 (by decide), s1.other 7 (by decide), di] <;> rfl) m14.backed m14.val
  have tr14 := tr13.trans s14.trace
  have c12 : cc (stage r (k+14)) 5 = decide (¬ (loadBe32 f 30 = cfg.providerIpBe)) := by
    rw [cc,g14,cmpNE]
    rw [s13.other 11 (by decide), s12.val, s11.other 0 (by decide), s11.val, s10.val, s9.val, s9.other 11 (by decide), s8.val]
    rw [s8.other 11 (by decide), s7.val, s6.other 0 (by decide), s6.val, s5.other 0 (by decide), s5.val, s4.other 0 (by decide), s4.val]
    rw [s3.val, s2.val, s1.val]
    simp only [narrow32,BitVec.setWidth_eq]
    rw [ipv4 f 30,decide_eq_decide]
    exact not_congr UInt32.toBitVec_inj
  by_cases ok12 : loadBe32 f 30 = cfg.providerIpBe
  case neg =>
    have bad := ok12
    have s15 := Net.cond8 o s14.dest 5 0x66 true (by rw [c12]; exact decide_eq_true bad) code206682 (by decide)
    have tr15 := tr14.trans s15.trace
    refine .inl ⟨_,tr15,s15.dest,?_,?_,(Bool.eq_false_iff.mpr fun ok => bad ((allowedEgressFrame_spec ok).2.2.2.2.2.2.2.2.2.2.2.1))⟩
    · rw [s15.regs 4, s14.regs 4, s13.other 4 (by decide), s12.other 4 (by decide), s11.other 4 (by decide), s10.other 4 (by decide), s9.other 4 (by decide), s8.other 4 (by decide)]
      rw [s7.other 4 (by decide), s6.other 4 (by decide), s5.other 4 (by decide), s4.other 4 (by decide), s3.other 4 (by decide), s2.other 4 (by decide), s1.other 4 (by decide), ptr]
    · rw [s15.regs 0, s14.regs 0, s13.val]
  have s15 := Net.cond8 o s14.dest 5 0x66 false (by rw [c12]; exact decide_eq_false (fun no => no ok12)) code206682 (by decide)
  have tr15 := tr14.trans s15.trace
  refine .inr ⟨s15.dest,tr15,?_,?_,?_,?_,?_,?_,?_,?_,?_,ok12⟩
  · rw [s15.regs 4, s14.regs 4, s13.other 4 (by decide), s12.other 4 (by decide), s11.other 4 (by decide), s10.other 4 (by decide), s9.other 4 (by decide), s8.other 4 (by decide)]
    rw [s7.other 4 (by decide), s6.other 4 (by decide), s5.other 4 (by decide), s4.other 4 (by decide), s3.other 4 (by decide), s2.other 4 (by decide), s1.other 4 (by decide), ptr]
  · rw [s15.regs 6, s14.regs 6, s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide)]
    rw [s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si]
  · rw [s15.regs 7, s14.regs 7, s13.other 7 (by decide), s12.other 7 (by decide), s11.other 7 (by decide), s10.other 7 (by decide), s9.other 7 (by decide), s8.other 7 (by decide)]
    rw [s7.other 7 (by decide), s6.other 7 (by decide), s5.other 7 (by decide), s4.other 7 (by decide), s3.other 7 (by decide), s2.other 7 (by decide), s1.other 7 (by decide), di]
  · rw [s15.regs 1, s14.regs 1, s13.other 1 (by decide), s12.other 1 (by decide), s11.other 1 (by decide), s10.other 1 (by decide), s9.other 1 (by decide), s8.other 1 (by decide)]
    rw [s7.other 1 (by decide), s6.other 1 (by decide), s5.other 1 (by decide), s4.other 1 (by decide), s3.other 1 (by decide), s2.other 1 (by decide), s1.other 1 (by decide), cx]
  · rw [s15.regs 2, s14.regs 2, s13.other 2 (by decide), s12.other 2 (by decide), s11.other 2 (by decide), s10.other 2 (by decide), s9.other 2 (by decide), s8.other 2 (by decide)]
    rw [s7.other 2 (by decide), s6.other 2 (by decide), s5.other 2 (by decide), s4.other 2 (by decide), s3.other 2 (by decide), s2.other 2 (by decide), s1.other 2 (by decide), len]
  · rw [s15.regs 9, s14.regs 9, s13.other 9 (by decide), s12.other 9 (by decide), s11.other 9 (by decide), s10.other 9 (by decide), s9.other 9 (by decide), s8.other 9 (by decide)]
    rw [s7.other 9 (by decide), s6.other 9 (by decide), s5.other 9 (by decide), s4.other 9 (by decide), s3.other 9 (by decide), s2.other 9 (by decide), s1.other 9 (by decide), r9]
  · rw [s15.regs 8, s14.regs 8, s13.other 8 (by decide), s12.other 8 (by decide), s11.other 8 (by decide), s10.other 8 (by decide), s9.other 8 (by decide), s8.other 8 (by decide)]
    rw [s7.other 8 (by decide), s6.other 8 (by decide), s5.other 8 (by decide), s4.other 8 (by decide), s3.other 8 (by decide), s2.other 8 (by decide), s1.val]
  · rw [s15.regs 10, s14.regs 10, s13.other 10 (by decide), s12.other 10 (by decide), s11.other 10 (by decide), s10.other 10 (by decide), s9.other 10 (by decide), s8.other 10 (by decide)]
    rw [s7.other 10 (by decide), s6.other 10 (by decide), s5.other 10 (by decide), s4.val]
  · rw [s15.regs 0, s14.regs 0, s13.val]

end Egress
end Net
end JobChannel.HTTPS.Agent.Low
