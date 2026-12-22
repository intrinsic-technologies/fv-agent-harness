import Harness.Proofs.NetBits
import Harness.Proofs.EthHeadOps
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

structure Args (r : KernelRun) (k : Nat) (sp fp cp : Word) (f : ByteArray) : Prop where
  ptr : R r k 4 = sp
  si : R r k 6 = fp
  di : R r k 7 = cp
  len : R r k 2 = BitVec.ofNat 64 f.size

def Denied (r : KernelRun) (k : Nat) (root sp : Word) (cfg : FilterConfig) (f : ByteArray) :=
  ∃ l, Trace r k l noneAt ∧ Reached r l root 0x2066ea ∧ R r l 4 = sp ∧ R r l 0 = 0 ∧
    allowedEgressFrame cfg f = false

theorem Denied.prepend (d : Denied r l root sp cfg f) (tr : Trace r k l noneAt) :
    Denied r k root sp cfg f := by
  obtain ⟨j,t,h⟩ := d
  exact ⟨j,tr.trans t,h⟩

theorem deny (o : Ordinary r) (h : Reached r l root 0x2066e8) (t : Trace r k l noneAt)
    (ptr : R r l 4 = sp) (no : allowedEgressFrame cfg f = false) : Denied r k root sp cfg f := by
  have z := op2066e8 o h
  exact ⟨_,t.trans z.trace,z.dest,(z.other 4 (by decide)).trans ptr,z.val,no⟩

private theorem macEq (ok : allowedEgressFrame cfg f = true) (i : Nat) (hi : i < 12) :
    oct f i = macAt cfg i := by
  obtain ⟨_,_,a,b,_⟩ := allowedEgressFrame_spec ok
  simp only [macMatchesAt,Bool.and_eq_true,beq_iff_eq] at a b
  obtain ⟨⟨⟨⟨⟨e0,e1⟩,e2⟩,e3⟩,e4⟩,e5⟩ := a
  obtain ⟨⟨⟨⟨⟨e6,e7⟩,e8⟩,e9⟩,e10⟩,e11⟩ := b
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8
  · exact e9
  · exact e10
  · exact e11

private theorem nop206545 (o : Ordinary r) (h : Reached r k root 0x206545) :
    Keep r k root 0x206550 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .sib 0 (some 0) 0 (.d32 0)
  have bytes : encodeNopM [0x66,0x66,0x2e] am = [0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00] := by decide
  have size : nopMemLen [0x66,0x66,0x2e] am = 11 := by decide
  obtain ⟨t, step, e⟩ := plain h 0x206550
    (nop_m_effect_step 0x206545 [0x66,0x66,0x2e] (by decide) (by decide) am (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x206545 [0x66,0x66,0x2e] (by decide) (by decide) am (by decide) (by decide) (by decide))
    h.pc (bytes ▸ code206545) (by rw [size]; rfl) rfl
  exact Net.keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl)

private theorem byte0 (o : Ordinary r) (h : Reached r k root 0x206550)
    (src : Available r k fp cp cfg f noneAt) (enough : 54 ≤ f.size)
    (args : Args r k sp fp cp f) (w : Word) (idx : R r k 0 = w) (i : Nat)
    (hi : i < 12) (addr : w + 2 = BitVec.ofNat 64 i) (more : w ≠ 4)
    (last : (w + 1).toNat < 5) :
    Denied r k root sp cfg f ∨
      (Reached r (k+7) root 0x206550 ∧ Trace r k (k+7) noneAt ∧ Args r (k+7) sp fp cp f ∧
        R r (k+7) 0 = w + 1 ∧ oct f i = macAt cfg i) := by
  obtain ⟨s1,g1⟩ := op206550 o h
  have tr1 := s1.trace
  have s2 := Net.cond8 o s1.dest 4 0x1e false (by rw [cc,g1,cmpE,idx]; exact decide_eq_false more) code206554 (by decide)
  have tr2 := tr1.trans s2.trace
  have m3 := (src.read tr2).frame.byte i (by omega)
  have s3 := op206556 o s2.dest (a := here fp i)
    (by rw [s2.regs 6, s1.regs 6, args.si]; rw [s2.regs 0, s1.regs 0, idx, BitVec.shiftLeft_zero, BitVec.add_assoc, addr]; rfl) m3.backed m3.val
  have tr3 := tr2.trans s3.trace
  have s4 := op20655c o s3.dest
  have tr4 := tr3.trans s4.trace
  have m5 := (src.read tr4).mac.byte i hi
  obtain ⟨s5,g5⟩ := op206560 o s4.dest (a := here cp i)
    (by rw [s4.other 7 (by decide), s3.other 7 (by decide), s2.regs 7, s1.regs 7, args.di]; rw [s4.other 0 (by decide), s3.other 0 (by decide), s2.regs 0, s1.regs 0, idx, BitVec.shiftLeft_zero, BitVec.add_assoc, addr]; rfl) m5.backed m5.val
  have tr5 := tr4.trans s5.trace
  obtain ⟨s6,g6⟩ := op206565 o s5.dest
  have tr6 := tr5.trans s6.trace
  have cmp : cc (stage r (k+6)) 4 = decide (oct f i = macAt cfg i) := by
    rw [g6,cc,g5,cmpE,s4.other 8 (by decide),s3.val,narrow8,BitVec.setWidth_eq,
      decide_eq_decide,UInt8.toBitVec_inj]
  by_cases good : oct f i = macAt cfg i
  · have s7 := Net.cond8 o s6.dest 4 0xe6 true (by rw [cmp]; exact decide_eq_true good) code206568 (by decide)
    refine .inr ⟨s7.dest,tr6.trans s7.trace,⟨?_,?_,?_,?_⟩,?_,good⟩
    · rw [s7.regs 4, s6.other 4 (by decide), s5.regs 4, s4.other 4 (by decide), s3.other 4 (by decide), s2.regs 4, s1.regs 4, args.ptr]
    · rw [s7.regs 6, s6.other 6 (by decide), s5.regs 6, s4.other 6 (by decide), s3.other 6 (by decide), s2.regs 6, s1.regs 6, args.si]
    · rw [s7.regs 7, s6.other 7 (by decide), s5.regs 7, s4.other 7 (by decide), s3.other 7 (by decide), s2.regs 7, s1.regs 7, args.di]
    · rw [s7.regs 2, s6.other 2 (by decide), s5.regs 2, s4.other 2 (by decide), s3.other 2 (by decide), s2.regs 2, s1.regs 2, args.len]
    · rw [s7.regs 0, s6.val, s5.regs 1, s4.val, s3.other 0 (by decide), s2.regs 0, s1.regs 0, idx]
  have s7 := Net.cond8 o s6.dest 4 0xe6 false (by rw [cmp]; exact decide_eq_false good) code206568 (by decide)
  have tr7 := tr6.trans s7.trace
  obtain ⟨s8,g8⟩ := op20656a o s7.dest
  have tr8 := tr7.trans s8.trace
  have s9 := Net.cond32 o s8.dest 2 0x00000174 true (by rw [cc,g8,cmpB, s7.regs 1, s6.other 1 (by decide), s5.regs 1, s4.val, s3.other 0 (by decide), s2.regs 0, s1.regs 0, idx]; exact decide_eq_true last) code20656e (by decide)
  have tr9 := tr8.trans s9.trace
  refine .inl (deny o s9.dest tr9 ?_ (Bool.eq_false_iff.mpr fun ok => good (macEq ok i hi)))
  rw [s9.regs 4, s8.regs 4, s7.regs 4, s6.other 4 (by decide), s5.regs 4, s4.other 4 (by decide), s3.other 4 (by decide), s2.regs 4]
  rw [s1.regs 4, args.ptr]

theorem mac0 (o : Ordinary r) (h : Reached r k root 0x206533)
    (src : Available r k fp cp cfg f noneAt) (enough : 54 ≤ f.size) (args : Args r k sp fp cp f) :
    Denied r k root sp cfg f ∨
      (Reached r (k+42) root 0x206574 ∧ Trace r k (k+42) noneAt ∧ Args r (k+42) sp fp cp f ∧
        macMatchesAt f 0 cfg.nextHopMac = true) := by
  have tr0 : Trace r k k noneAt := .refl
  have m1 := (src.read tr0).frame.byte 0 (by omega)
  have s1 := op206533 o h (a := here fp 0)
    (by rw [args.si] <;> rfl) m1.backed m1.val
  have tr1 := s1.trace
  have m2 := (src.read tr1).mac.byte 0 (by decide)
  obtain ⟨s2,g2⟩ := op206536 o s1.dest (a := here cp 0)
    (by rw [s1.other 7 (by decide), args.di] <;> rfl) m2.backed m2.val
  have tr2 := tr1.trans s2.trace
  have cmp : cc (stage r (k+2)) 5 = decide (oct f 0 ≠ macAt cfg 0) := by
    rw [cc,g2,cmpNE,s1.val,narrow8,BitVec.setWidth_eq,decide_eq_decide]
    exact not_congr UInt8.toBitVec_inj
  by_cases eq0 : oct f 0 = macAt cfg 0
  case neg =>
    have j := Net.cond32 o s2.dest 5 0x000001aa true (by rw [cmp]; exact decide_eq_true eq0) code206538 (by decide)
    exact .inl (deny o j.dest (tr2.trans j.trace) (by rw [j.regs,s2.regs,s1.other 4 (by decide),args.ptr])
      (Bool.eq_false_iff.mpr fun ok => eq0 (macEq ok 0 (by decide))))
  have s3 := Net.cond32 o s2.dest 5 0x000001aa false (by rw [cmp]; simp [eq0]) code206538 (by decide)
  have tr3 := tr2.trans s3.trace
  have s4 := op20653e o s3.dest
  have tr4 := tr3.trans s4.trace
  have s5 := nop206545 o s4.dest
  have tr5 := tr4.trans s5.trace
  have a0 : Args r (k+5) sp fp cp f := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [s5.regs 4, s4.other 4 (by decide), s3.regs 4, s2.regs 4, s1.other 4 (by decide), args.ptr]
    · rw [s5.regs 6, s4.other 6 (by decide), s3.regs 6, s2.regs 6, s1.other 6 (by decide), args.si]
    · rw [s5.regs 7, s4.other 7 (by decide), s3.regs 7, s2.regs 7, s1.other 7 (by decide), args.di]
    · rw [s5.regs 2, s4.other 2 (by decide), s3.regs 2, s2.regs 2, s1.other 2 (by decide), args.len]
  have ax0 : R r (k+5) 0 = 0xffffffffffffffff := by rw [s5.regs,s4.val]
  have h0 := s5.dest
  have t0 := tr5
  rcases byte0 o h0 (src.next t0) enough a0 0xffffffffffffffff ax0 1
      (by decide) (by decide) (by decide) (by decide) with no | ⟨h1,u1,a1,ax1,eq1⟩
  · exact .inl (no.prepend t0)
  have t1 := t0.trans u1
  rcases byte0 o h1 (src.next t1) enough a1 0 ax1 2
      (by decide) (by decide) (by decide) (by decide) with no | ⟨h2,u2,a2,ax2,eq2⟩
  · exact .inl (no.prepend t1)
  have t2 := t1.trans u2
  rcases byte0 o h2 (src.next t2) enough a2 1 ax2 3
      (by decide) (by decide) (by decide) (by decide) with no | ⟨h3,u3,a3,ax3,eq3⟩
  · exact .inl (no.prepend t2)
  have t3 := t2.trans u3
  rcases byte0 o h3 (src.next t3) enough a3 2 ax3 4
      (by decide) (by decide) (by decide) (by decide) with no | ⟨h4,u4,a4,ax4,eq4⟩
  · exact .inl (no.prepend t3)
  have t4 := t3.trans u4
  rcases byte0 o h4 (src.next t4) enough a4 3 ax4 5
      (by decide) (by decide) (by decide) (by decide) with no | ⟨h5,u5,a5,ax5,eq5⟩
  · exact .inl (no.prepend t4)
  have t5 := t4.trans u5
  obtain ⟨z,g⟩ := op206550 o h5
  have j := Net.cond8 o z.dest 4 0x1e true (by rw [cc,g,cmpE,ax5]; decide) code206554 (by decide)
  refine .inr ⟨j.dest,(t5.trans z.trace).trans j.trace,⟨?_,?_,?_,?_⟩,?_⟩
  · rw [j.regs,z.regs,a5.ptr]
  · rw [j.regs,z.regs,a5.si]
  · rw [j.regs,z.regs,a5.di]
  · rw [j.regs,z.regs,a5.len]
  · simp only [macMatchesAt,Bool.and_eq_true,beq_iff_eq]
    exact ⟨⟨⟨⟨⟨eq0,eq1⟩,eq2⟩,eq3⟩,eq4⟩,eq5⟩

private theorem nop206583 (o : Ordinary r) (h : Reached r k root 0x206583) :
    Keep r k root 0x206590 := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .sib 0 (some 0) 0 (.d32 0)
  have bytes : encodeNopM [0x66,0x66,0x66,0x66,0x2e] am = [0x66,0x66,0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00] := by decide
  have size : nopMemLen [0x66,0x66,0x66,0x66,0x2e] am = 13 := by decide
  obtain ⟨t, step, e⟩ := plain h 0x206590
    (nop_m_effect_step 0x206583 [0x66,0x66,0x66,0x66,0x2e] (by decide) (by decide) am (by decide) (by decide) (by decide))
    (nop_m_effect_exact 0x206583 [0x66,0x66,0x66,0x66,0x2e] (by decide) (by decide) am (by decide) (by decide) (by decide))
    h.pc (bytes ▸ code206583) (by rw [size]; rfl) rfl
  exact Net.keep step o (fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl)

private theorem byte1 (o : Ordinary r) (h : Reached r k root 0x206590)
    (src : Available r k fp cp cfg f noneAt) (enough : 54 ≤ f.size)
    (args : Args r k sp fp cp f) (w : Word) (idx : R r k 0 = w) (i : Nat)
    (hi : i < 12) (addr : w + 7 = BitVec.ofNat 64 i) (more : w ≠ 5)
    (last : (w + 1 - 1).toNat < 5) :
    Denied r k root sp cfg f ∨
      (Reached r (k+7) root 0x206590 ∧ Trace r k (k+7) noneAt ∧ Args r (k+7) sp fp cp f ∧
        R r (k+7) 0 = w + 1 ∧ oct f i = macAt cfg i) := by
  obtain ⟨s1,g1⟩ := op206590 o h
  have tr1 := s1.trace
  have s2 := Net.cond8 o s1.dest 4 0x21 false (by rw [cc,g1,cmpE,idx]; exact decide_eq_false more) code206594 (by decide)
  have tr2 := tr1.trans s2.trace
  have m3 := (src.read tr2).frame.byte i (by omega)
  have s3 := op206596 o s2.dest (a := here fp i)
    (by rw [s2.regs 6, s1.regs 6, args.si]; rw [s2.regs 0, s1.regs 0, idx, BitVec.shiftLeft_zero, BitVec.add_assoc, addr]; rfl) m3.backed m3.val
  have tr3 := tr2.trans s3.trace
  have s4 := op20659c o s3.dest
  have tr4 := tr3.trans s4.trace
  have m5 := (src.read tr4).mac.byte i hi
  obtain ⟨s5,g5⟩ := op2065a0 o s4.dest (a := here cp i)
    (by rw [s4.other 7 (by decide), s3.other 7 (by decide), s2.regs 7, s1.regs 7, args.di]; rw [s4.other 0 (by decide), s3.other 0 (by decide), s2.regs 0, s1.regs 0, idx, BitVec.shiftLeft_zero, BitVec.add_assoc, addr]; rfl) m5.backed m5.val
  have tr5 := tr4.trans s5.trace
  obtain ⟨s6,g6⟩ := op2065a5 o s5.dest
  have tr6 := tr5.trans s6.trace
  have cmp : cc (stage r (k+6)) 4 = decide (oct f i = macAt cfg i) := by
    rw [g6,cc,g5,cmpE,s4.other 8 (by decide),s3.val,narrow8,BitVec.setWidth_eq,
      decide_eq_decide,UInt8.toBitVec_inj]
  by_cases good : oct f i = macAt cfg i
  · have s7 := Net.cond8 o s6.dest 4 0xe6 true (by rw [cmp]; exact decide_eq_true good) code2065a8 (by decide)
    refine .inr ⟨s7.dest,tr6.trans s7.trace,⟨?_,?_,?_,?_⟩,?_,good⟩
    · rw [s7.regs 4, s6.other 4 (by decide), s5.regs 4, s4.other 4 (by decide), s3.other 4 (by decide), s2.regs 4, s1.regs 4, args.ptr]
    · rw [s7.regs 6, s6.other 6 (by decide), s5.regs 6, s4.other 6 (by decide), s3.other 6 (by decide), s2.regs 6, s1.regs 6, args.si]
    · rw [s7.regs 7, s6.other 7 (by decide), s5.regs 7, s4.other 7 (by decide), s3.other 7 (by decide), s2.regs 7, s1.regs 7, args.di]
    · rw [s7.regs 2, s6.other 2 (by decide), s5.regs 2, s4.other 2 (by decide), s3.other 2 (by decide), s2.regs 2, s1.regs 2, args.len]
    · rw [s7.regs 0, s6.val, s5.regs 1, s4.val, s3.other 0 (by decide), s2.regs 0, s1.regs 0, idx]
  have s7 := Net.cond8 o s6.dest 4 0xe6 false (by rw [cmp]; exact decide_eq_false good) code2065a8 (by decide)
  have tr7 := tr6.trans s7.trace
  have s8 := op2065aa o s7.dest
  have tr8 := tr7.trans s8.trace
  obtain ⟨s9,g9⟩ := op2065ad o s8.dest
  have tr9 := tr8.trans s9.trace
  have s10 := Net.cond32 o s9.dest 2 0x00000131 true (by rw [cc,g9,cmpB, s8.val, s7.regs 1, s6.other 1 (by decide), s5.regs 1, s4.val, s3.other 0 (by decide), s2.regs 0, s1.regs 0, idx]; exact decide_eq_true last) code2065b1 (by decide)
  have tr10 := tr9.trans s10.trace
  refine .inl (deny o s10.dest tr10 ?_ (Bool.eq_false_iff.mpr fun ok => good (macEq ok i hi)))
  rw [s10.regs 4, s9.regs 4, s8.other 4 (by decide), s7.regs 4, s6.other 4 (by decide), s5.regs 4, s4.other 4 (by decide), s3.other 4 (by decide)]
  rw [s2.regs 4, s1.regs 4, args.ptr]

theorem mac1 (o : Ordinary r) (h : Reached r k root 0x206574)
    (src : Available r k fp cp cfg f noneAt) (enough : 54 ≤ f.size) (args : Args r k sp fp cp f) :
    Denied r k root sp cfg f ∨
      (Reached r (k+42) root 0x2065b7 ∧ Trace r k (k+42) noneAt ∧ Args r (k+42) sp fp cp f ∧
        macMatchesAt f 6 cfg.nicMac = true) := by
  have tr0 : Trace r k k noneAt := .refl
  have m1 := (src.read tr0).frame.byte 6 (by omega)
  have s1 := op206574 o h (a := here fp 6)
    (by rw [args.si] <;> rfl) m1.backed m1.val
  have tr1 := s1.trace
  have m2 := (src.read tr1).mac.byte 6 (by decide)
  obtain ⟨s2,g2⟩ := op206578 o s1.dest (a := here cp 6)
    (by rw [s1.other 7 (by decide), args.di] <;> rfl) m2.backed m2.val
  have tr2 := tr1.trans s2.trace
  have cmp : cc (stage r (k+2)) 5 = decide (oct f 6 ≠ macAt cfg 6) := by
    rw [cc,g2,cmpNE,s1.val,narrow8,BitVec.setWidth_eq,decide_eq_decide]
    exact not_congr UInt8.toBitVec_inj
  by_cases eq0 : oct f 6 = macAt cfg 6
  case neg =>
    have j := Net.cond32 o s2.dest 5 0x00000167 true (by rw [cmp]; exact decide_eq_true eq0) code20657b (by decide)
    exact .inl (deny o j.dest (tr2.trans j.trace) (by rw [j.regs,s2.regs,s1.other 4 (by decide),args.ptr])
      (Bool.eq_false_iff.mpr fun ok => eq0 (macEq ok 6 (by decide))))
  have s3 := Net.cond32 o s2.dest 5 0x00000167 false (by rw [cmp]; simp [eq0]) code20657b (by decide)
  have tr3 := tr2.trans s3.trace
  have s4 := op206581 o s3.dest
  have tr4 := tr3.trans s4.trace
  have s5 := nop206583 o s4.dest
  have tr5 := tr4.trans s5.trace
  have a0 : Args r (k+5) sp fp cp f := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [s5.regs 4, s4.other 4 (by decide), s3.regs 4, s2.regs 4, s1.other 4 (by decide), args.ptr]
    · rw [s5.regs 6, s4.other 6 (by decide), s3.regs 6, s2.regs 6, s1.other 6 (by decide), args.si]
    · rw [s5.regs 7, s4.other 7 (by decide), s3.regs 7, s2.regs 7, s1.other 7 (by decide), args.di]
    · rw [s5.regs 2, s4.other 2 (by decide), s3.regs 2, s2.regs 2, s1.other 2 (by decide), args.len]
  have ax0 : R r (k+5) 0 = 0 := by rw [s5.regs,s4.val]
  have h0 := s5.dest
  have t0 := tr5
  rcases byte1 o h0 (src.next t0) enough a0 0 ax0 7
      (by decide) (by decide) (by decide) (by decide) with no | ⟨h1,u1,a1,ax1,eq1⟩
  · exact .inl (no.prepend t0)
  have t1 := t0.trans u1
  rcases byte1 o h1 (src.next t1) enough a1 1 ax1 8
      (by decide) (by decide) (by decide) (by decide) with no | ⟨h2,u2,a2,ax2,eq2⟩
  · exact .inl (no.prepend t1)
  have t2 := t1.trans u2
  rcases byte1 o h2 (src.next t2) enough a2 2 ax2 9
      (by decide) (by decide) (by decide) (by decide) with no | ⟨h3,u3,a3,ax3,eq3⟩
  · exact .inl (no.prepend t2)
  have t3 := t2.trans u3
  rcases byte1 o h3 (src.next t3) enough a3 3 ax3 10
      (by decide) (by decide) (by decide) (by decide) with no | ⟨h4,u4,a4,ax4,eq4⟩
  · exact .inl (no.prepend t3)
  have t4 := t3.trans u4
  rcases byte1 o h4 (src.next t4) enough a4 4 ax4 11
      (by decide) (by decide) (by decide) (by decide) with no | ⟨h5,u5,a5,ax5,eq5⟩
  · exact .inl (no.prepend t4)
  have t5 := t4.trans u5
  obtain ⟨z,g⟩ := op206590 o h5
  have j := Net.cond8 o z.dest 4 0x21 true (by rw [cc,g,cmpE,ax5]; decide) code206594 (by decide)
  refine .inr ⟨j.dest,(t5.trans z.trace).trans j.trace,⟨?_,?_,?_,?_⟩,?_⟩
  · rw [j.regs,z.regs,a5.ptr]
  · rw [j.regs,z.regs,a5.si]
  · rw [j.regs,z.regs,a5.di]
  · rw [j.regs,z.regs,a5.len]
  · simp only [macMatchesAt,Bool.and_eq_true,beq_iff_eq]
    exact ⟨⟨⟨⟨⟨eq0,eq1⟩,eq2⟩,eq3⟩,eq4⟩,eq5⟩

end Egress
end Net
end JobChannel.HTTPS.Agent.Low
