import Harness.Proofs.NetBits
import Harness.Proofs.EthTcp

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

structure EarlyOK (cfg : FilterConfig) (f : ByteArray) : Prop where
  h1 : 54 ≤ f.size
  h2 : f.size ≤ 1514
  h3 : macMatchesAt f 0 cfg.nextHopMac = true
  h4 : macMatchesAt f 6 cfg.nicMac = true
  h5 : loadBe16 f 12 = 0x0800
  h6 : oct f 14 = 0x45
  h7 : 40 ≤ (loadBe16 f 16).toNat
  h8 : 14 + (loadBe16 f 16).toNat = f.size
  h9 : loadBe16 f 20 &&& 0x3fff = 0
  h10 : oct f 23 = 6
  h11 : loadBe32 f 26 = cfg.localIpBe
  h12 : loadBe32 f 30 = cfg.providerIpBe

private theorem complete (early : EarlyOK cfg f)
    (h13 : ipv4HeaderChecksumValid f = true)
    (h14 : 5 ≤ (oct f 46 >>> 4).toNat)
    (h15 : 4 * (oct f 46 >>> 4).toNat ≤ tcpCount f)
    (h16 : loadBe16 f 36 = cfg.providerPort)
    : allowedEgressFrame cfg f = tcpChecksumValid f (tcpCount f) := by
  rw [Bool.eq_iff_iff]
  constructor
  · exact fun ok => (allowedEgressFrame_spec ok).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · intro tcpOk
    simp only [allowedEgressFrame,allowedPacket,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨early.h1,early.h2⟩,early.h3⟩,early.h4⟩,early.h5⟩,early.h6⟩,early.h7⟩,early.h8⟩,early.h9⟩,early.h10⟩,early.h11⟩,early.h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,tcpOk⟩

private theorem dataSmall (a : UInt8) :
    (a.toBitVec.setWidth 32).toNat < 80 ↔ ¬5 ≤ (a >>> 4).toNat := by
  rw [BitVec.toNat_setWidth,UInt8.toNat_toBitVec,UInt8.toNat_shiftRight]
  change a.toNat % 2^32 < 80 ↔ ¬5 ≤ a.toNat >>> 4
  rw [Nat.shiftRight_eq_div_pow]
  have := a.toNat_lt
  omega

private theorem clearTwo (x : BitVec 32) : (x >>> 2) &&& 0xfffffffc#32 = (x >>> 4) <<< 2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem countEq (v : UInt16) (lo : 40 ≤ v.toNat) :
    (v.toBitVec.setWidth 64 + 0xffffffffffffffec).setWidth 32 = BitVec.ofNat 32 (v.toNat-20) := by
  rw [sum32,narrow32]
  have e : v.toBitVec.setWidth 32 = BitVec.ofNat 32 v.toNat := widened v
  conv => lhs; rw [e,show v.toNat = (v.toNat-20)+20 by omega,BitVec.ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

def Checked (r : KernelRun) (k : Nat) (root sp : Word) (cfg : FilterConfig) (f : ByteArray) :=
  ∃ l, Reached r l root 0x2066e5 ∧ Trace r k l noneAt ∧ R r l 4 = sp ∧
    R r l 0 = answer (allowedEgressFrame cfg f)

theorem Checked.prepend (a : Checked r l root sp cfg f) (t : Trace r k l noneAt) :
    Checked r k root sp cfg f := by
  obtain ⟨j,d,u,z⟩ := a
  exact ⟨j,d,t.trans u,z⟩

private theorem fail (o : Ordinary r) (h : Reached r l root 0x2066e3)
    (t : Trace r k l noneAt) (ptr : R r l 4 = sp) (no : allowedEgressFrame cfg f = false) :
    Checked r k root sp cfg f := by
  have z := op2066e3 o h
  exact ⟨_,z.dest,t.trans z.trace,(z.other 4 (by decide)).trans ptr,by rw [no,z.val]; rfl⟩

private theorem port (o : Ordinary r) (h : Reached r k root 0x2066eb)
    (src : Available r k fp cp cfg f noneAt) (a : HeaderRegs r k sp fp cp f)
    (early : EarlyOK cfg f) (h13 : ipv4HeaderChecksumValid f = true)
    (h14 : 5 ≤ (oct f 46 >>> 4).toNat) (h15 : 4 * (oct f 46 >>> 4).toNat ≤ tcpCount f)
    (cnt : dword r k 11 = BitVec.ofNat 32 (tcpCount f)) : Checked r k root sp cfg f := by
  have enough := early.h1
  have tr0 : Trace r k k noneAt := .refl
  have m1 := (src.read tr0).frame.half 36 (by omega)
  have s1 := op2066eb o h (a := here fp 36)
    (by rw [a.si] <;> rfl) m1.backed m1.val
  have tr1 := s1.trace
  have s2 := op2066ef o s1.dest
  have tr2 := tr1.trans s2.trace
  have s3 := op2066f3 o s2.dest
  have tr3 := tr2.trans s3.trace
  have m4 := (src.read tr3).port
  obtain ⟨s4,g4⟩ := op2066f5 o s3.dest (a := cp+20)
    (by rw [s3.other 7 (by decide), s2.other 7 (by decide), s1.other 7 (by decide), a.di] <;> rfl) m4.backed m4.val
  have tr4 := tr3.trans s4.trace
  have c16 : cc (stage r (k+4)) 5 = decide (loadBe16 f 36 ≠ cfg.providerPort) := by
    rw [cc,g4,cmpNE,s3.other 3 (by decide),s2.val,s1.val,narrow16,BitVec.setWidth_eq,
      swap f 36,decide_eq_decide]
    exact not_congr UInt16.toBitVec_inj
  by_cases h16 : loadBe16 f 36 = cfg.providerPort
  case neg =>
    have bad := h16
    have s5 := Net.cond8 o s4.dest 5 0xea true (by rw [c16]; exact decide_eq_true bad) code2066f9 (by decide)
    have no : allowedEgressFrame cfg f = false := (Bool.eq_false_iff.mpr fun ok => bad ((allowedEgressFrame_spec ok).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
    exact ⟨_,s5.dest,tr4.trans s5.trace,by rw [s5.regs,s4.regs,s3.other 4 (by decide),
      s2.other 4 (by decide),s1.other 4 (by decide),a.ptr],by rw [s5.regs,s4.regs,s3.val,no]; rfl⟩
  have s5 := Net.cond8 o s4.dest 5 0xea false (by rw [c16]; simp [h16]) code2066f9 (by decide)
  have tr5 := tr4.trans s5.trace
  have pres : Pres r k (k+5) 11 := by
    intro j h0 h3 _
    rw [s5.regs j, s4.regs j, s3.other j h0, s2.other j h3, s1.other j h3]
  have cnt' : dword r (k+5) 11 = BitVec.ofNat 32 (tcpCount f) := by
    unfold dword
    rw [s5.regs 11, s4.regs 11, s3.other 11 (by decide), s2.other 11 (by decide), s1.other 11 (by decide)]
    exact cnt
  obtain ⟨l,d,t,p,z⟩ := tcp o s5.dest (src.next tr5) enough early.h2 early.h7 early.h8
    (a.next pres) cnt'
  exact ⟨l,d,tr5.trans t,p,by rw [complete early h13 h14 h15 h16,z]⟩

private theorem offsets (o : Ordinary r) (h : Reached r k root 0x2066c4)
    (src : Available r k fp cp cfg f noneAt) (a : HeaderRegs r k sp fp cp f)
    (early : EarlyOK cfg f)
    (acc : dword r k 0 = carry (carry (csumAddPairs f 14 10 0).toBitVec)) :
    Checked r k root sp cfg f := by
  have enough := early.h1
  obtain ⟨s1,g1⟩ := op2066c4 o h
  have tr1 := s1.trace
  have c13 : cc (stage r (k+1)) 5 = decide (¬ipv4HeaderChecksumValid f = true) := by
    unfold dword at acc
    rw [cc,g1,cmpNE,acc,decide_eq_decide,ipv4HeaderChecksumValid,beq_iff_eq]
    exact not_congr (foldedEq _)
  by_cases h13 : ipv4HeaderChecksumValid f = true
  case neg =>
    have bad := h13
    have s2 := Net.cond8 o s1.dest 5 0x18 true (by rw [c13]; exact decide_eq_true bad) code2066c9 (by decide)
    refine fail o s2.dest (tr1.trans s2.trace) ?_ (Bool.eq_false_iff.mpr fun ok => bad ((allowedEgressFrame_spec ok).2.2.2.2.2.2.2.2.2.2.2.2.1))
    rw [s2.regs 4, s1.regs 4, a.ptr]
  have s2 := Net.cond8 o s1.dest 5 0x18 false (by rw [c13]; simp [h13]) code2066c9 (by decide)
  have tr2 := tr1.trans s2.trace
  have m3 := (src.read tr2).frame.byte 46 (by omega)
  have s3 := op2066cb o s2.dest (a := here fp 46)
    (by rw [s2.regs 6,s1.regs 6,a.si] <;> rfl) m3.backed m3.val
  have tr3 := tr2.trans s3.trace
  obtain ⟨s4,g4⟩ := op2066cf o s3.dest
  have tr4 := tr3.trans s4.trace
  have c14 : cc (stage r (k+4)) 2 = decide (¬5 ≤ (oct f 46 >>> 4).toNat) := by
    rw [cc,g4,cmpB,s3.val,narrow32,decide_eq_decide]
    exact dataSmall _
  by_cases h14 : 5 ≤ (oct f 46 >>> 4).toNat
  case neg =>
    have bad := h14
    have s5 := Net.cond8 o s4.dest 2 0x0f true (by rw [c14]; exact decide_eq_true bad) code2066d2 (by decide)
    refine fail o s5.dest (tr4.trans s5.trace) ?_ (Bool.eq_false_iff.mpr fun ok => bad ((allowedEgressFrame_spec ok).2.2.2.2.2.2.2.2.2.2.2.2.2.1))
    rw [s5.regs 4, s4.regs 4, s3.other 4 (by decide), s2.regs 4, s1.regs 4, a.ptr]
  have s5 := Net.cond8 o s4.dest 2 0x0f false (by rw [c14]; exact decide_eq_false (fun no => no h14)) code2066d2 (by decide)
  have tr5 := tr4.trans s5.trace
  have s6 := op2066d4 o s5.dest
  have tr6 := tr5.trans s6.trace
  have s7 := op2066d8 o s6.dest
  have tr7 := tr6.trans s7.trace
  have s8 := op2066db o s7.dest
  have tr8 := tr7.trans s8.trace
  obtain ⟨s9,g9⟩ := op2066de o s8.dest
  have tr9 := tr8.trans s9.trace
  have count : dword r (k+8) 11 = BitVec.ofNat 32 (tcpCount f) := by
    unfold dword
    rw [s8.other 11 (by decide), s7.other 11 (by decide), s6.val, s5.regs 1, s4.regs 1, s3.other 1 (by decide), s2.regs 1, s1.regs 1]
    rw [a.total, narrow32, BitVec.setWidth_eq, countEq _ early.h7]
    rfl
  have c15 : cc (stage r (k+9)) 3 = decide (4 * (oct f 46 >>> 4).toNat ≤ tcpCount f) := by
    unfold dword at count
    rw [cc,g9,cmpAE,count]
    rw [s8.val, s7.val, s6.other 0 (by decide), s5.regs 0, s4.regs 0, s3.val]
    simp only [narrow32,BitVec.setWidth_eq]
    change decide ((((oct f 46).toBitVec.setWidth 32 >>> 2) &&& 0xfffffffc#32).toNat ≤ (BitVec.ofNat 32 (tcpCount f)).toNat) = _
    rw [clearTwo ((oct f 46).toBitVec.setWidth 32),offset,scaled]
    have := (oct f 46 >>> 4).toNat_lt
    have := (loadBe16 f 16).toNat_lt
    rw [nat32 _ (by omega),nat32 _ (by unfold tcpCount; omega)]
  by_cases h15 : 4 * (oct f 46 >>> 4).toNat ≤ tcpCount f
  case neg =>
    have bad := h15
    have s10 := Net.cond8 o s9.dest 3 0x08 false (by rw [c15]; exact decide_eq_false bad) code2066e1 (by decide)
    refine fail o s10.dest (tr9.trans s10.trace) ?_ (Bool.eq_false_iff.mpr fun ok => bad ((allowedEgressFrame_spec ok).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
    rw [s10.regs 4, s9.regs 4, s8.other 4 (by decide), s7.other 4 (by decide), s6.other 4 (by decide), s5.regs 4, s4.regs 4, s3.other 4 (by decide)]
    rw [s2.regs 4, s1.regs 4, a.ptr]
  have s10 := Net.cond8 o s9.dest 3 0x08 true (by rw [c15]; exact decide_eq_true h15) code2066e1 (by decide)
  have tr10 := tr9.trans s10.trace
  have pres : Pres r k (k+10) 11 := by
    intro j h0 _ h11
    rw [s10.regs j, s9.regs j, s8.other j h0, s7.other j h0, s6.other j h11, s5.regs j, s4.regs j, s3.other j h0]
    rw [s2.regs j, s1.regs j]
  have cnt : dword r (k+10) 11 = BitVec.ofNat 32 (tcpCount f) := by
    unfold dword
    rw [s10.regs,s9.regs]
    exact count
  exact (port o s10.dest (src.next tr10) (a.next pres) early h13 h14 h15 cnt).prepend tr10

theorem checks (o : Ordinary r) (h : Reached r k root 0x206690)
    (src : Available r k fp cp cfg f noneAt) (a : HeaderRegs r k sp fp cp f)
    (early : EarlyOK cfg f) (zero : R r k 0 = 0) (idx : R r k 11 = 0xfffffffffffffffe) :
    Checked r k root sp cfg f := by
  obtain ⟨l,b,t,p,v⟩ := ipPairs o src early.h1 10 14 0 rfl h a.si (by decide) idx
    (by unfold dword; rw [zero]; rfl)
  obtain ⟨j,c,u,q,z⟩ := ipFold o b
  rw [v] at z
  have tr := t.trans u
  exact (offsets o c (src.next tr) (a.next (p.trans q)) early z).prepend tr

end Egress
end Net
end JobChannel.HTTPS.Agent.Low
