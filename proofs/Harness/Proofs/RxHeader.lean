import Harness.Proofs.NetBits
import Harness.Proofs.RxHeadOps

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
def matchesEndpoints (fc : FilterConfig) (x : ByteArray) : Bool :=
  macMatchesAt x 0 fc.nicMac && macMatchesAt x 6 fc.nextHopMac &&
  (loadBe16 x 12 == 0x0800) && (oct x 14 == 0x45) &&
  ((loadBe16 x 20 &&& (0x3FFF : UInt16)) == 0) && (oct x 23 == 6) &&
  (loadBe32 x 26 == fc.providerIpBe) && (loadBe32 x 30 == fc.localIpBe) &&
  (loadBe16 x 34 == fc.providerPort)

private theorem unfragmented (n : UInt16) :
    n.toUInt32.toBitVec &&& (0x3fff : B) = 0 ↔ n &&& 0x3fff = 0 := by
  rw [← UInt16.toUInt32_inj, UInt16.toUInt32_and, ← UInt32.toBitVec_inj]
  rfl

def headerOk (fc : FilterConfig) (x : ByteArray) : Bool :=
  let total := (loadBe16 x 16).toNat
  let off := (oct x 46 >>> 4).toNat
  matchesEndpoints fc x && decide (40 ≤ total) && decide (14 + total ≤ x.size) &&
    decide (5 ≤ off) && decide (4 * off ≤ tcpCount x)

private theorem halfEq (x y : UInt16) :
    x.toBitVec.setWidth 32 = y.toBitVec.setWidth 32 ↔ x = y :=
  (UInt32.toBitVec_inj (a := x.toUInt32) (b := y.toUInt32)).trans UInt16.toUInt32_inj

private theorem macEq (cfg : FilterConfig) (f : ByteArray) :
    ((((((0 : Word).setWidth 32 ||| (le4 (oct f 0) (oct f 1) (oct f 2) (oct f 3) ^^^
      le4 (macAt cfg 6) (macAt cfg 7) (macAt cfg 8) (macAt cfg 9))) |||
      ((le2 (oct f 4) (oct f 5)).setWidth 32 ^^^ (le2 (macAt cfg 10) (macAt cfg 11)).setWidth 32)) |||
      (le4 (oct f 6) (oct f 7) (oct f 8) (oct f 9) ^^^
      le4 (macAt cfg 0) (macAt cfg 1) (macAt cfg 2) (macAt cfg 3))) |||
      ((le2 (oct f 10) (oct f 11)).setWidth 32 ^^^ (le2 (macAt cfg 4) (macAt cfg 5)).setWidth 32)) = 0) ↔
      (macMatchesAt f 0 cfg.nicMac && macMatchesAt f 6 cfg.nextHopMac) = true := by
  simp only [or_zero,xor_zero,le4eq,le2eq,macMatchesAt,Bool.and_eq_true,beq_iff_eq,and_assoc]
  exact ⟨fun h => h.2, fun h => ⟨rfl,h⟩⟩

theorem endpoints (o : Ordinary r) (h : Reached r k root 0x207570)
    (src : Available r k fp cp cfg f noneAt) (enough : 54 ≤ f.size)
    (si : R r k 6 = fp) (di : R r k 7 = cp) :
    Reached r (k+68) root 0x207643 ∧ Trace r k (k+68) noneAt ∧
    R r (k+68) 6 = fp ∧ R r (k+68) 2 = R r k 2 ∧ R r (k+68) 4 = R r k 4 ∧
    (dword r (k+68) 8 = 0 ↔ matchesEndpoints cfg f = true) := by
  have s1 := op207570 o h
  have tr1 := s1.trace
  have m2 := (src.read tr1).frame.word 0 (by omega)
  have s2 := op207573 o s1.dest (a := here fp 0)
    (by rw [s1.other 6 (by decide), si] <;> rfl) m2.backed m2.val
  have tr2 := tr1.trans s2.trace
  have m3 := (src.read tr2).mac.word 6 (by decide)
  have s3 := op207575 o s2.dest (a := here cp 6)
    (by rw [s2.other 7 (by decide), s1.other 7 (by decide), di] <;> rfl) m3.backed m3.val
  have tr3 := tr2.trans s3.trace
  have s4 := op207578 o s3.dest
  have tr4 := tr3.trans s4.trace
  have s5 := op20757a o s4.dest
  have tr5 := tr4.trans s5.trace
  have m6 := (src.read tr5).frame.half 4 (by omega)
  have s6 := op20757d o s5.dest (a := here fp 4)
    (by rw [s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m6.backed m6.val
  have tr6 := tr5.trans s6.trace
  have m7 := (src.read tr6).mac.half 10 (by decide)
  have s7 := op207581 o s6.dest (a := here cp 10)
    (by rw [s6.other 7 (by decide), s5.other 7 (by decide), s4.other 7 (by decide), s3.other 7 (by decide), s2.other 7 (by decide), s1.other 7 (by decide), di] <;> rfl) m7.backed m7.val
  have tr7 := tr6.trans s7.trace
  have s8 := op207585 o s7.dest
  have tr8 := tr7.trans s8.trace
  have s9 := op207587 o s8.dest
  have tr9 := tr8.trans s9.trace
  have m10 := (src.read tr9).frame.word 6 (by omega)
  have s10 := op20758a o s9.dest (a := here fp 6)
    (by rw [s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide)]
        rw [s1.other 6 (by decide), si] <;> rfl) m10.backed m10.val
  have tr10 := tr9.trans s10.trace
  have m11 := (src.read tr10).mac.word 0 (by decide)
  have s11 := op20758d o s10.dest (a := here cp 0)
    (by rw [s10.other 7 (by decide), s9.other 7 (by decide), s8.other 7 (by decide), s7.other 7 (by decide), s6.other 7 (by decide), s5.other 7 (by decide), s4.other 7 (by decide), s3.other 7 (by decide)]
        rw [s2.other 7 (by decide), s1.other 7 (by decide), di] <;> rfl) m11.backed m11.val
  have tr11 := tr10.trans s11.trace
  have s12 := op20758f o s11.dest
  have tr12 := tr11.trans s12.trace
  have s13 := op207591 o s12.dest
  have tr13 := tr12.trans s13.trace
  have m14 := (src.read tr13).frame.half 10 (by omega)
  have s14 := op207594 o s13.dest (a := here fp 10)
    (by rw [s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide)]
        rw [s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m14.backed m14.val
  have tr14 := tr13.trans s14.trace
  have m15 := (src.read tr14).mac.half 4 (by decide)
  have s15 := op207598 o s14.dest (a := here cp 4)
    (by rw [s14.other 7 (by decide), s13.other 7 (by decide), s12.other 7 (by decide), s11.other 7 (by decide), s10.other 7 (by decide), s9.other 7 (by decide), s8.other 7 (by decide), s7.other 7 (by decide)]
        rw [s6.other 7 (by decide), s5.other 7 (by decide), s4.other 7 (by decide), s3.other 7 (by decide), s2.other 7 (by decide), s1.other 7 (by decide), di] <;> rfl) m15.backed m15.val
  have tr15 := tr14.trans s15.trace
  have s16 := op20759c o s15.dest
  have tr16 := tr15.trans s16.trace
  have s17 := op20759e o s16.dest
  have tr17 := tr16.trans s17.trace
  have m18 := (src.read tr17).frame.byte 12 (by omega)
  have s18 := op2075a1 o s17.dest (a := here fp 12)
    (by rw [s17.other 6 (by decide), s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide)]
        rw [s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide)]
        rw [s1.other 6 (by decide), si] <;> rfl) m18.backed m18.val
  have tr18 := tr17.trans s18.trace
  have s19 := op2075a5 o s18.dest
  have tr19 := tr18.trans s19.trace
  have m20 := (src.read tr19).frame.byte 13 (by omega)
  have s20 := op2075a8 o s19.dest (a := here fp 13)
    (by rw [s19.other 6 (by decide), s18.other 6 (by decide), s17.other 6 (by decide), s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide), s12.other 6 (by decide)]
        rw [s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide)]
        rw [s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m20.backed m20.val
  have tr20 := tr19.trans s20.trace
  have s21 := op2075ac o s20.dest
  have tr21 := tr20.trans s21.trace
  have s22 := op2075ae o s21.dest
  have tr22 := tr21.trans s22.trace
  have s23 := op2075b3 o s22.dest
  have tr23 := tr22.trans s23.trace
  have m24 := (src.read tr23).frame.byte 14 (by omega)
  have s24 := op2075b6 o s23.dest (a := here fp 14)
    (by rw [s23.other 6 (by decide), s22.other 6 (by decide), s21.other 6 (by decide), s20.other 6 (by decide), s19.other 6 (by decide), s18.other 6 (by decide), s17.other 6 (by decide), s16.other 6 (by decide)]
        rw [s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide)]
        rw [s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m24.backed m24.val
  have tr24 := tr23.trans s24.trace
  have s25 := op2075ba o s24.dest
  have tr25 := tr24.trans s25.trace
  have s26 := op2075bd o s25.dest
  have tr26 := tr25.trans s26.trace
  have m27 := (src.read tr26).frame.byte 20 (by omega)
  have s27 := op2075c0 o s26.dest (a := here fp 20)
    (by rw [s26.other 6 (by decide), s25.other 6 (by decide), s24.other 6 (by decide), s23.other 6 (by decide), s22.other 6 (by decide), s21.other 6 (by decide), s20.other 6 (by decide), s19.other 6 (by decide)]
        rw [s18.other 6 (by decide), s17.other 6 (by decide), s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide)]
        rw [s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide)]
        rw [s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m27.backed m27.val
  have tr27 := tr26.trans s27.trace
  have s28 := op2075c4 o s27.dest
  have tr28 := tr27.trans s28.trace
  have m29 := (src.read tr28).frame.byte 21 (by omega)
  have s29 := op2075c7 o s28.dest (a := here fp 21)
    (by rw [s28.other 6 (by decide), s27.other 6 (by decide), s26.other 6 (by decide), s25.other 6 (by decide), s24.other 6 (by decide), s23.other 6 (by decide), s22.other 6 (by decide), s21.other 6 (by decide)]
        rw [s20.other 6 (by decide), s19.other 6 (by decide), s18.other 6 (by decide), s17.other 6 (by decide), s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide)]
        rw [s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide)]
        rw [s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m29.backed m29.val
  have tr29 := tr28.trans s29.trace
  have s30 := op2075cb o s29.dest
  have tr30 := tr29.trans s30.trace
  have s31 := op2075cd o s30.dest
  have tr31 := tr30.trans s31.trace
  have s32 := op2075d2 o s31.dest
  have tr32 := tr31.trans s32.trace
  have m33 := (src.read tr32).frame.byte 23 (by omega)
  have s33 := op2075d5 o s32.dest (a := here fp 23)
    (by rw [s32.other 6 (by decide), s31.other 6 (by decide), s30.other 6 (by decide), s29.other 6 (by decide), s28.other 6 (by decide), s27.other 6 (by decide), s26.other 6 (by decide), s25.other 6 (by decide)]
        rw [s24.other 6 (by decide), s23.other 6 (by decide), s22.other 6 (by decide), s21.other 6 (by decide), s20.other 6 (by decide), s19.other 6 (by decide), s18.other 6 (by decide), s17.other 6 (by decide)]
        rw [s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide)]
        rw [s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide)]
        rw [si] <;> rfl) m33.backed m33.val
  have tr33 := tr32.trans s33.trace
  have s34 := op2075d9 o s33.dest
  have tr34 := tr33.trans s34.trace
  have s35 := op2075dc o s34.dest
  have tr35 := tr34.trans s35.trace
  have m36 := (src.read tr35).frame.byte 26 (by omega)
  have s36 := op2075df o s35.dest (a := here fp 26)
    (by rw [s35.other 6 (by decide), s34.other 6 (by decide), s33.other 6 (by decide), s32.other 6 (by decide), s31.other 6 (by decide), s30.other 6 (by decide), s29.other 6 (by decide), s28.other 6 (by decide)]
        rw [s27.other 6 (by decide), s26.other 6 (by decide), s25.other 6 (by decide), s24.other 6 (by decide), s23.other 6 (by decide), s22.other 6 (by decide), s21.other 6 (by decide), s20.other 6 (by decide)]
        rw [s19.other 6 (by decide), s18.other 6 (by decide), s17.other 6 (by decide), s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide), s12.other 6 (by decide)]
        rw [s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide)]
        rw [s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m36.backed m36.val
  have tr36 := tr35.trans s36.trace
  have s37 := op2075e3 o s36.dest
  have tr37 := tr36.trans s37.trace
  have m38 := (src.read tr37).frame.byte 27 (by omega)
  have s38 := op2075e6 o s37.dest (a := here fp 27)
    (by rw [s37.other 6 (by decide), s36.other 6 (by decide), s35.other 6 (by decide), s34.other 6 (by decide), s33.other 6 (by decide), s32.other 6 (by decide), s31.other 6 (by decide), s30.other 6 (by decide)]
        rw [s29.other 6 (by decide), s28.other 6 (by decide), s27.other 6 (by decide), s26.other 6 (by decide), s25.other 6 (by decide), s24.other 6 (by decide), s23.other 6 (by decide), s22.other 6 (by decide)]
        rw [s21.other 6 (by decide), s20.other 6 (by decide), s19.other 6 (by decide), s18.other 6 (by decide), s17.other 6 (by decide), s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide)]
        rw [s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide)]
        rw [s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m38.backed m38.val
  have tr38 := tr37.trans s38.trace
  have s39 := op2075ea o s38.dest
  have tr39 := tr38.trans s39.trace
  have s40 := op2075ec o s39.dest
  have tr40 := tr39.trans s40.trace
  have m41 := (src.read tr40).frame.byte 28 (by omega)
  have s41 := op2075ef o s40.dest (a := here fp 28)
    (by rw [s40.other 6 (by decide), s39.other 6 (by decide), s38.other 6 (by decide), s37.other 6 (by decide), s36.other 6 (by decide), s35.other 6 (by decide), s34.other 6 (by decide), s33.other 6 (by decide)]
        rw [s32.other 6 (by decide), s31.other 6 (by decide), s30.other 6 (by decide), s29.other 6 (by decide), s28.other 6 (by decide), s27.other 6 (by decide), s26.other 6 (by decide), s25.other 6 (by decide)]
        rw [s24.other 6 (by decide), s23.other 6 (by decide), s22.other 6 (by decide), s21.other 6 (by decide), s20.other 6 (by decide), s19.other 6 (by decide), s18.other 6 (by decide), s17.other 6 (by decide)]
        rw [s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide)]
        rw [s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide)]
        rw [si] <;> rfl) m41.backed m41.val
  have tr41 := tr40.trans s41.trace
  have s42 := op2075f3 o s41.dest
  have tr42 := tr41.trans s42.trace
  have s43 := op2075f5 o s42.dest
  have tr43 := tr42.trans s43.trace
  have m44 := (src.read tr43).frame.byte 29 (by omega)
  have s44 := op2075f8 o s43.dest (a := here fp 29)
    (by rw [s43.other 6 (by decide), s42.other 6 (by decide), s41.other 6 (by decide), s40.other 6 (by decide), s39.other 6 (by decide), s38.other 6 (by decide), s37.other 6 (by decide), s36.other 6 (by decide)]
        rw [s35.other 6 (by decide), s34.other 6 (by decide), s33.other 6 (by decide), s32.other 6 (by decide), s31.other 6 (by decide), s30.other 6 (by decide), s29.other 6 (by decide), s28.other 6 (by decide)]
        rw [s27.other 6 (by decide), s26.other 6 (by decide), s25.other 6 (by decide), s24.other 6 (by decide), s23.other 6 (by decide), s22.other 6 (by decide), s21.other 6 (by decide), s20.other 6 (by decide)]
        rw [s19.other 6 (by decide), s18.other 6 (by decide), s17.other 6 (by decide), s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide), s12.other 6 (by decide)]
        rw [s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide)]
        rw [s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m44.backed m44.val
  have tr44 := tr43.trans s44.trace
  have s45 := op2075fc o s44.dest
  have tr45 := tr44.trans s45.trace
  have m46 := (src.read tr45).provider
  have s46 := op2075fe o s45.dest (a := cp+16)
    (by rw [s45.other 7 (by decide), s44.other 7 (by decide), s43.other 7 (by decide), s42.other 7 (by decide), s41.other 7 (by decide), s40.other 7 (by decide), s39.other 7 (by decide), s38.other 7 (by decide)]
        rw [s37.other 7 (by decide), s36.other 7 (by decide), s35.other 7 (by decide), s34.other 7 (by decide), s33.other 7 (by decide), s32.other 7 (by decide), s31.other 7 (by decide), s30.other 7 (by decide)]
        rw [s29.other 7 (by decide), s28.other 7 (by decide), s27.other 7 (by decide), s26.other 7 (by decide), s25.other 7 (by decide), s24.other 7 (by decide), s23.other 7 (by decide), s22.other 7 (by decide)]
        rw [s21.other 7 (by decide), s20.other 7 (by decide), s19.other 7 (by decide), s18.other 7 (by decide), s17.other 7 (by decide), s16.other 7 (by decide), s15.other 7 (by decide), s14.other 7 (by decide)]
        rw [s13.other 7 (by decide), s12.other 7 (by decide), s11.other 7 (by decide), s10.other 7 (by decide), s9.other 7 (by decide), s8.other 7 (by decide), s7.other 7 (by decide), s6.other 7 (by decide)]
        rw [s5.other 7 (by decide), s4.other 7 (by decide), s3.other 7 (by decide), s2.other 7 (by decide), s1.other 7 (by decide), di] <;> rfl) m46.backed m46.val
  have tr46 := tr45.trans s46.trace
  have s47 := op207601 o s46.dest
  have tr47 := tr46.trans s47.trace
  have s48 := op207603 o s47.dest
  have tr48 := tr47.trans s48.trace
  have m49 := (src.read tr48).frame.byte 30 (by omega)
  have s49 := op207606 o s48.dest (a := here fp 30)
    (by rw [s48.other 6 (by decide), s47.other 6 (by decide), s46.other 6 (by decide), s45.other 6 (by decide), s44.other 6 (by decide), s43.other 6 (by decide), s42.other 6 (by decide), s41.other 6 (by decide)]
        rw [s40.other 6 (by decide), s39.other 6 (by decide), s38.other 6 (by decide), s37.other 6 (by decide), s36.other 6 (by decide), s35.other 6 (by decide), s34.other 6 (by decide), s33.other 6 (by decide)]
        rw [s32.other 6 (by decide), s31.other 6 (by decide), s30.other 6 (by decide), s29.other 6 (by decide), s28.other 6 (by decide), s27.other 6 (by decide), s26.other 6 (by decide), s25.other 6 (by decide)]
        rw [s24.other 6 (by decide), s23.other 6 (by decide), s22.other 6 (by decide), s21.other 6 (by decide), s20.other 6 (by decide), s19.other 6 (by decide), s18.other 6 (by decide), s17.other 6 (by decide)]
        rw [s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide)]
        rw [s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide)]
        rw [si] <;> rfl) m49.backed m49.val
  have tr49 := tr48.trans s49.trace
  have s50 := op20760a o s49.dest
  have tr50 := tr49.trans s50.trace
  have m51 := (src.read tr50).frame.byte 31 (by omega)
  have s51 := op20760d o s50.dest (a := here fp 31)
    (by rw [s50.other 6 (by decide), s49.other 6 (by decide), s48.other 6 (by decide), s47.other 6 (by decide), s46.other 6 (by decide), s45.other 6 (by decide), s44.other 6 (by decide), s43.other 6 (by decide)]
        rw [s42.other 6 (by decide), s41.other 6 (by decide), s40.other 6 (by decide), s39.other 6 (by decide), s38.other 6 (by decide), s37.other 6 (by decide), s36.other 6 (by decide), s35.other 6 (by decide)]
        rw [s34.other 6 (by decide), s33.other 6 (by decide), s32.other 6 (by decide), s31.other 6 (by decide), s30.other 6 (by decide), s29.other 6 (by decide), s28.other 6 (by decide), s27.other 6 (by decide)]
        rw [s26.other 6 (by decide), s25.other 6 (by decide), s24.other 6 (by decide), s23.other 6 (by decide), s22.other 6 (by decide), s21.other 6 (by decide), s20.other 6 (by decide), s19.other 6 (by decide)]
        rw [s18.other 6 (by decide), s17.other 6 (by decide), s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide)]
        rw [s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide)]
        rw [s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m51.backed m51.val
  have tr51 := tr50.trans s51.trace
  have s52 := op207611 o s51.dest
  have tr52 := tr51.trans s52.trace
  have s53 := op207613 o s52.dest
  have tr53 := tr52.trans s53.trace
  have m54 := (src.read tr53).frame.byte 32 (by omega)
  have s54 := op207616 o s53.dest (a := here fp 32)
    (by rw [s53.other 6 (by decide), s52.other 6 (by decide), s51.other 6 (by decide), s50.other 6 (by decide), s49.other 6 (by decide), s48.other 6 (by decide), s47.other 6 (by decide), s46.other 6 (by decide)]
        rw [s45.other 6 (by decide), s44.other 6 (by decide), s43.other 6 (by decide), s42.other 6 (by decide), s41.other 6 (by decide), s40.other 6 (by decide), s39.other 6 (by decide), s38.other 6 (by decide)]
        rw [s37.other 6 (by decide), s36.other 6 (by decide), s35.other 6 (by decide), s34.other 6 (by decide), s33.other 6 (by decide), s32.other 6 (by decide), s31.other 6 (by decide), s30.other 6 (by decide)]
        rw [s29.other 6 (by decide), s28.other 6 (by decide), s27.other 6 (by decide), s26.other 6 (by decide), s25.other 6 (by decide), s24.other 6 (by decide), s23.other 6 (by decide), s22.other 6 (by decide)]
        rw [s21.other 6 (by decide), s20.other 6 (by decide), s19.other 6 (by decide), s18.other 6 (by decide), s17.other 6 (by decide), s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide)]
        rw [s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide)]
        rw [s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m54.backed m54.val
  have tr54 := tr53.trans s54.trace
  have s55 := op20761a o s54.dest
  have tr55 := tr54.trans s55.trace
  have s56 := op20761c o s55.dest
  have tr56 := tr55.trans s56.trace
  have m57 := (src.read tr56).frame.byte 33 (by omega)
  have s57 := op20761f o s56.dest (a := here fp 33)
    (by rw [s56.other 6 (by decide), s55.other 6 (by decide), s54.other 6 (by decide), s53.other 6 (by decide), s52.other 6 (by decide), s51.other 6 (by decide), s50.other 6 (by decide), s49.other 6 (by decide)]
        rw [s48.other 6 (by decide), s47.other 6 (by decide), s46.other 6 (by decide), s45.other 6 (by decide), s44.other 6 (by decide), s43.other 6 (by decide), s42.other 6 (by decide), s41.other 6 (by decide)]
        rw [s40.other 6 (by decide), s39.other 6 (by decide), s38.other 6 (by decide), s37.other 6 (by decide), s36.other 6 (by decide), s35.other 6 (by decide), s34.other 6 (by decide), s33.other 6 (by decide)]
        rw [s32.other 6 (by decide), s31.other 6 (by decide), s30.other 6 (by decide), s29.other 6 (by decide), s28.other 6 (by decide), s27.other 6 (by decide), s26.other 6 (by decide), s25.other 6 (by decide)]
        rw [s24.other 6 (by decide), s23.other 6 (by decide), s22.other 6 (by decide), s21.other 6 (by decide), s20.other 6 (by decide), s19.other 6 (by decide), s18.other 6 (by decide), s17.other 6 (by decide)]
        rw [s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide)]
        rw [s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide)]
        rw [si] <;> rfl) m57.backed m57.val
  have tr57 := tr56.trans s57.trace
  have s58 := op207623 o s57.dest
  have tr58 := tr57.trans s58.trace
  have m59 := (src.read tr58).localIp
  have s59 := op207625 o s58.dest (a := cp+12)
    (by rw [s58.other 7 (by decide), s57.other 7 (by decide), s56.other 7 (by decide), s55.other 7 (by decide), s54.other 7 (by decide), s53.other 7 (by decide), s52.other 7 (by decide), s51.other 7 (by decide)]
        rw [s50.other 7 (by decide), s49.other 7 (by decide), s48.other 7 (by decide), s47.other 7 (by decide), s46.other 7 (by decide), s45.other 7 (by decide), s44.other 7 (by decide), s43.other 7 (by decide)]
        rw [s42.other 7 (by decide), s41.other 7 (by decide), s40.other 7 (by decide), s39.other 7 (by decide), s38.other 7 (by decide), s37.other 7 (by decide), s36.other 7 (by decide), s35.other 7 (by decide)]
        rw [s34.other 7 (by decide), s33.other 7 (by decide), s32.other 7 (by decide), s31.other 7 (by decide), s30.other 7 (by decide), s29.other 7 (by decide), s28.other 7 (by decide), s27.other 7 (by decide)]
        rw [s26.other 7 (by decide), s25.other 7 (by decide), s24.other 7 (by decide), s23.other 7 (by decide), s22.other 7 (by decide), s21.other 7 (by decide), s20.other 7 (by decide), s19.other 7 (by decide)]
        rw [s18.other 7 (by decide), s17.other 7 (by decide), s16.other 7 (by decide), s15.other 7 (by decide), s14.other 7 (by decide), s13.other 7 (by decide), s12.other 7 (by decide), s11.other 7 (by decide)]
        rw [s10.other 7 (by decide), s9.other 7 (by decide), s8.other 7 (by decide), s7.other 7 (by decide), s6.other 7 (by decide), s5.other 7 (by decide), s4.other 7 (by decide), s3.other 7 (by decide)]
        rw [s2.other 7 (by decide), s1.other 7 (by decide), di] <;> rfl) m59.backed m59.val
  have tr59 := tr58.trans s59.trace
  have s60 := op207628 o s59.dest
  have tr60 := tr59.trans s60.trace
  have s61 := op20762a o s60.dest
  have tr61 := tr60.trans s61.trace
  have m62 := (src.read tr61).frame.byte 34 (by omega)
  have s62 := op20762d o s61.dest (a := here fp 34)
    (by rw [s61.other 6 (by decide), s60.other 6 (by decide), s59.other 6 (by decide), s58.other 6 (by decide), s57.other 6 (by decide), s56.other 6 (by decide), s55.other 6 (by decide), s54.other 6 (by decide)]
        rw [s53.other 6 (by decide), s52.other 6 (by decide), s51.other 6 (by decide), s50.other 6 (by decide), s49.other 6 (by decide), s48.other 6 (by decide), s47.other 6 (by decide), s46.other 6 (by decide)]
        rw [s45.other 6 (by decide), s44.other 6 (by decide), s43.other 6 (by decide), s42.other 6 (by decide), s41.other 6 (by decide), s40.other 6 (by decide), s39.other 6 (by decide), s38.other 6 (by decide)]
        rw [s37.other 6 (by decide), s36.other 6 (by decide), s35.other 6 (by decide), s34.other 6 (by decide), s33.other 6 (by decide), s32.other 6 (by decide), s31.other 6 (by decide), s30.other 6 (by decide)]
        rw [s29.other 6 (by decide), s28.other 6 (by decide), s27.other 6 (by decide), s26.other 6 (by decide), s25.other 6 (by decide), s24.other 6 (by decide), s23.other 6 (by decide), s22.other 6 (by decide)]
        rw [s21.other 6 (by decide), s20.other 6 (by decide), s19.other 6 (by decide), s18.other 6 (by decide), s17.other 6 (by decide), s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide)]
        rw [s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide)]
        rw [s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m62.backed m62.val
  have tr62 := tr61.trans s62.trace
  have s63 := op207631 o s62.dest
  have tr63 := tr62.trans s63.trace
  have m64 := (src.read tr63).frame.byte 35 (by omega)
  have s64 := op207634 o s63.dest (a := here fp 35)
    (by rw [s63.other 6 (by decide), s62.other 6 (by decide), s61.other 6 (by decide), s60.other 6 (by decide), s59.other 6 (by decide), s58.other 6 (by decide), s57.other 6 (by decide), s56.other 6 (by decide)]
        rw [s55.other 6 (by decide), s54.other 6 (by decide), s53.other 6 (by decide), s52.other 6 (by decide), s51.other 6 (by decide), s50.other 6 (by decide), s49.other 6 (by decide), s48.other 6 (by decide)]
        rw [s47.other 6 (by decide), s46.other 6 (by decide), s45.other 6 (by decide), s44.other 6 (by decide), s43.other 6 (by decide), s42.other 6 (by decide), s41.other 6 (by decide), s40.other 6 (by decide)]
        rw [s39.other 6 (by decide), s38.other 6 (by decide), s37.other 6 (by decide), s36.other 6 (by decide), s35.other 6 (by decide), s34.other 6 (by decide), s33.other 6 (by decide), s32.other 6 (by decide)]
        rw [s31.other 6 (by decide), s30.other 6 (by decide), s29.other 6 (by decide), s28.other 6 (by decide), s27.other 6 (by decide), s26.other 6 (by decide), s25.other 6 (by decide), s24.other 6 (by decide)]
        rw [s23.other 6 (by decide), s22.other 6 (by decide), s21.other 6 (by decide), s20.other 6 (by decide), s19.other 6 (by decide), s18.other 6 (by decide), s17.other 6 (by decide), s16.other 6 (by decide)]
        rw [s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide)]
        rw [s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m64.backed m64.val
  have tr64 := tr63.trans s64.trace
  have s65 := op207638 o s64.dest
  have tr65 := tr64.trans s65.trace
  have m66 := (src.read tr65).port
  have s66 := op20763a o s65.dest (a := cp+20)
    (by rw [s65.other 7 (by decide), s64.other 7 (by decide), s63.other 7 (by decide), s62.other 7 (by decide), s61.other 7 (by decide), s60.other 7 (by decide), s59.other 7 (by decide), s58.other 7 (by decide)]
        rw [s57.other 7 (by decide), s56.other 7 (by decide), s55.other 7 (by decide), s54.other 7 (by decide), s53.other 7 (by decide), s52.other 7 (by decide), s51.other 7 (by decide), s50.other 7 (by decide)]
        rw [s49.other 7 (by decide), s48.other 7 (by decide), s47.other 7 (by decide), s46.other 7 (by decide), s45.other 7 (by decide), s44.other 7 (by decide), s43.other 7 (by decide), s42.other 7 (by decide)]
        rw [s41.other 7 (by decide), s40.other 7 (by decide), s39.other 7 (by decide), s38.other 7 (by decide), s37.other 7 (by decide), s36.other 7 (by decide), s35.other 7 (by decide), s34.other 7 (by decide)]
        rw [s33.other 7 (by decide), s32.other 7 (by decide), s31.other 7 (by decide), s30.other 7 (by decide), s29.other 7 (by decide), s28.other 7 (by decide), s27.other 7 (by decide), s26.other 7 (by decide)]
        rw [s25.other 7 (by decide), s24.other 7 (by decide), s23.other 7 (by decide), s22.other 7 (by decide), s21.other 7 (by decide), s20.other 7 (by decide), s19.other 7 (by decide), s18.other 7 (by decide)]
        rw [s17.other 7 (by decide), s16.other 7 (by decide), s15.other 7 (by decide), s14.other 7 (by decide), s13.other 7 (by decide), s12.other 7 (by decide), s11.other 7 (by decide), s10.other 7 (by decide)]
        rw [s9.other 7 (by decide), s8.other 7 (by decide), s7.other 7 (by decide), s6.other 7 (by decide), s5.other 7 (by decide), s4.other 7 (by decide), s3.other 7 (by decide), s2.other 7 (by decide)]
        rw [s1.other 7 (by decide), di] <;> rfl) m66.backed m66.val
  have tr66 := tr65.trans s66.trace
  have s67 := op20763e o s66.dest
  have tr67 := tr66.trans s67.trace
  have s68 := op207640 o s67.dest
  have tr68 := tr67.trans s68.trace
  refine ⟨s68.dest,tr68,?_,?_,?_,?_⟩
  · rw [s68.other 6 (by decide), s67.other 6 (by decide), s66.other 6 (by decide), s65.other 6 (by decide), s64.other 6 (by decide), s63.other 6 (by decide), s62.other 6 (by decide), s61.other 6 (by decide)]
    rw [s60.other 6 (by decide), s59.other 6 (by decide), s58.other 6 (by decide), s57.other 6 (by decide), s56.other 6 (by decide), s55.other 6 (by decide), s54.other 6 (by decide), s53.other 6 (by decide)]
    rw [s52.other 6 (by decide), s51.other 6 (by decide), s50.other 6 (by decide), s49.other 6 (by decide), s48.other 6 (by decide), s47.other 6 (by decide), s46.other 6 (by decide), s45.other 6 (by decide)]
    rw [s44.other 6 (by decide), s43.other 6 (by decide), s42.other 6 (by decide), s41.other 6 (by decide), s40.other 6 (by decide), s39.other 6 (by decide), s38.other 6 (by decide), s37.other 6 (by decide)]
    rw [s36.other 6 (by decide), s35.other 6 (by decide), s34.other 6 (by decide), s33.other 6 (by decide), s32.other 6 (by decide), s31.other 6 (by decide), s30.other 6 (by decide), s29.other 6 (by decide)]
    rw [s28.other 6 (by decide), s27.other 6 (by decide), s26.other 6 (by decide), s25.other 6 (by decide), s24.other 6 (by decide), s23.other 6 (by decide), s22.other 6 (by decide), s21.other 6 (by decide)]
    rw [s20.other 6 (by decide), s19.other 6 (by decide), s18.other 6 (by decide), s17.other 6 (by decide), s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide)]
    rw [s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide)]
    rw [s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si]
  · rw [s68.other 2 (by decide), s67.other 2 (by decide), s66.other 2 (by decide), s65.other 2 (by decide), s64.other 2 (by decide), s63.other 2 (by decide), s62.other 2 (by decide), s61.other 2 (by decide)]
    rw [s60.other 2 (by decide), s59.other 2 (by decide), s58.other 2 (by decide), s57.other 2 (by decide), s56.other 2 (by decide), s55.other 2 (by decide), s54.other 2 (by decide), s53.other 2 (by decide)]
    rw [s52.other 2 (by decide), s51.other 2 (by decide), s50.other 2 (by decide), s49.other 2 (by decide), s48.other 2 (by decide), s47.other 2 (by decide), s46.other 2 (by decide), s45.other 2 (by decide)]
    rw [s44.other 2 (by decide), s43.other 2 (by decide), s42.other 2 (by decide), s41.other 2 (by decide), s40.other 2 (by decide), s39.other 2 (by decide), s38.other 2 (by decide), s37.other 2 (by decide)]
    rw [s36.other 2 (by decide), s35.other 2 (by decide), s34.other 2 (by decide), s33.other 2 (by decide), s32.other 2 (by decide), s31.other 2 (by decide), s30.other 2 (by decide), s29.other 2 (by decide)]
    rw [s28.other 2 (by decide), s27.other 2 (by decide), s26.other 2 (by decide), s25.other 2 (by decide), s24.other 2 (by decide), s23.other 2 (by decide), s22.other 2 (by decide), s21.other 2 (by decide)]
    rw [s20.other 2 (by decide), s19.other 2 (by decide), s18.other 2 (by decide), s17.other 2 (by decide), s16.other 2 (by decide), s15.other 2 (by decide), s14.other 2 (by decide), s13.other 2 (by decide)]
    rw [s12.other 2 (by decide), s11.other 2 (by decide), s10.other 2 (by decide), s9.other 2 (by decide), s8.other 2 (by decide), s7.other 2 (by decide), s6.other 2 (by decide), s5.other 2 (by decide)]
    rw [s4.other 2 (by decide), s3.other 2 (by decide), s2.other 2 (by decide), s1.other 2 (by decide)]
  · rw [s68.other 4 (by decide), s67.other 4 (by decide), s66.other 4 (by decide), s65.other 4 (by decide), s64.other 4 (by decide), s63.other 4 (by decide), s62.other 4 (by decide), s61.other 4 (by decide)]
    rw [s60.other 4 (by decide), s59.other 4 (by decide), s58.other 4 (by decide), s57.other 4 (by decide), s56.other 4 (by decide), s55.other 4 (by decide), s54.other 4 (by decide), s53.other 4 (by decide)]
    rw [s52.other 4 (by decide), s51.other 4 (by decide), s50.other 4 (by decide), s49.other 4 (by decide), s48.other 4 (by decide), s47.other 4 (by decide), s46.other 4 (by decide), s45.other 4 (by decide)]
    rw [s44.other 4 (by decide), s43.other 4 (by decide), s42.other 4 (by decide), s41.other 4 (by decide), s40.other 4 (by decide), s39.other 4 (by decide), s38.other 4 (by decide), s37.other 4 (by decide)]
    rw [s36.other 4 (by decide), s35.other 4 (by decide), s34.other 4 (by decide), s33.other 4 (by decide), s32.other 4 (by decide), s31.other 4 (by decide), s30.other 4 (by decide), s29.other 4 (by decide)]
    rw [s28.other 4 (by decide), s27.other 4 (by decide), s26.other 4 (by decide), s25.other 4 (by decide), s24.other 4 (by decide), s23.other 4 (by decide), s22.other 4 (by decide), s21.other 4 (by decide)]
    rw [s20.other 4 (by decide), s19.other 4 (by decide), s18.other 4 (by decide), s17.other 4 (by decide), s16.other 4 (by decide), s15.other 4 (by decide), s14.other 4 (by decide), s13.other 4 (by decide)]
    rw [s12.other 4 (by decide), s11.other 4 (by decide), s10.other 4 (by decide), s9.other 4 (by decide), s8.other 4 (by decide), s7.other 4 (by decide), s6.other 4 (by decide), s5.other 4 (by decide)]
    rw [s4.other 4 (by decide), s3.other 4 (by decide), s2.other 4 (by decide), s1.other 4 (by decide)]
  · unfold dword
    rw [s68.val, s67.val, s67.other 8 (by decide), s66.other 0 (by decide), s66.val, s66.other 8 (by decide), s65.val, s65.other 8 (by decide)]
    rw [s64.other 0 (by decide), s64.val, s64.other 8 (by decide), s63.val, s63.other 8 (by decide), s62.val, s62.other 8 (by decide), s61.val]
    rw [s60.val, s60.other 8 (by decide), s59.other 0 (by decide), s59.val, s59.other 8 (by decide), s58.val, s58.other 8 (by decide), s57.other 0 (by decide)]
    rw [s57.val, s57.other 8 (by decide), s56.val, s56.other 8 (by decide), s55.val, s55.other 8 (by decide), s54.other 0 (by decide), s54.val]
    rw [s54.other 8 (by decide), s53.val, s53.other 8 (by decide), s52.val, s52.other 8 (by decide), s51.other 0 (by decide), s51.val, s51.other 8 (by decide)]
    rw [s50.val, s50.other 8 (by decide), s49.val, s49.other 8 (by decide), s48.val, s47.val, s47.other 8 (by decide), s46.other 0 (by decide)]
    rw [s46.val, s46.other 8 (by decide), s45.val, s45.other 8 (by decide), s44.other 0 (by decide), s44.val, s44.other 8 (by decide), s43.val]
    rw [s43.other 8 (by decide), s42.val, s42.other 8 (by decide), s41.other 0 (by decide), s41.val, s41.other 8 (by decide), s40.val, s40.other 8 (by decide)]
    rw [s39.val, s39.other 8 (by decide), s38.other 0 (by decide), s38.val, s38.other 8 (by decide), s37.val, s37.other 8 (by decide), s36.val]
    rw [s36.other 8 (by decide), s35.val, s34.val, s34.other 8 (by decide), s33.val, s33.other 8 (by decide), s32.val, s31.val]
    rw [s31.other 8 (by decide), s30.val, s30.other 8 (by decide), s29.other 0 (by decide), s29.val, s29.other 8 (by decide), s28.val, s28.other 8 (by decide)]
    rw [s27.val, s27.other 8 (by decide), s26.val, s25.val, s25.other 8 (by decide), s24.val, s24.other 8 (by decide), s23.val]
    rw [s22.val, s22.other 8 (by decide), s21.val, s21.other 8 (by decide), s20.other 0 (by decide), s20.val, s20.other 8 (by decide), s19.val]
    rw [s19.other 8 (by decide), s18.val, s18.other 8 (by decide), s17.val, s16.val, s16.other 8 (by decide), s15.other 0 (by decide), s15.val]
    rw [s15.other 8 (by decide), s14.val, s14.other 8 (by decide), s13.val, s12.val, s12.other 8 (by decide), s11.other 0 (by decide), s11.val]
    rw [s11.other 8 (by decide), s10.val, s10.other 8 (by decide), s9.val, s8.val, s8.other 8 (by decide), s7.other 0 (by decide), s7.val]
    rw [s7.other 8 (by decide), s6.val, s6.other 8 (by decide), s5.val, s4.val, s4.other 8 (by decide), s3.other 0 (by decide), s3.val]
    rw [s3.other 8 (by decide), s2.val, s2.other 8 (by decide), s1.val]
    simp only [narrow32, BitVec.setWidth_eq]
    rw [address f 26,address f 30,pair f 12,pair f 20,pair f 34]
    have ether (n : UInt16) : n.toUInt32.toBitVec = (0x800 : B) ↔ n = 0x800 :=
      (UInt32.toBitVec_inj (a := n.toUInt32) (b := (0x800 : UInt16).toUInt32)).trans
        UInt16.toUInt32_inj
    have version (n : UInt8) : n.toBitVec.setWidth 32 = (0x45 : B) ↔ n = 0x45 :=
      (UInt32.toBitVec_inj (a := n.toUInt32) (b := (0x45 : UInt8).toUInt32)).trans
        UInt8.toUInt32_inj
    have proto (n : UInt8) : n.toBitVec.setWidth 32 = (0x6 : B) ↔ n = 6 :=
      (UInt32.toBitVec_inj (a := n.toUInt32) (b := (6 : UInt8).toUInt32)).trans
        UInt8.toUInt32_inj
    have port (n : UInt16) : n.toUInt32.toBitVec = cfg.providerPort.toBitVec.setWidth 32 ↔
        n = cfg.providerPort := halfEq n cfg.providerPort
    rw [or_zero,or_zero,or_zero,or_zero,or_zero,or_zero,or_zero,macEq cfg f]
    simp only [xor_zero,unfragmented,ether,version,proto,port,UInt32.toBitVec_inj,
      matchesEndpoints,Bool.and_eq_true,beq_iff_eq]

theorem sizes (o : Ordinary r) (h : Reached r k root 0x207643)
    (src : Available r k fp cp cfg f noneAt) (enough : 54 ≤ f.size) (bound : f.size ≤ 1514)
    (si : R r k 6 = fp) (len : R r k 2 = BitVec.ofNat 64 f.size)
    (checks : dword r k 8 = 0 ↔ matchesEndpoints cfg f = true) :
    Reached r (k+28) root 0x207699 ∧ Trace r k (k+28) noneAt ∧
    R r (k+28) 6 = fp ∧ R r (k+28) 2 = BitVec.ofNat 64 f.size ∧ R r (k+28) 4 = R r k 4 ∧
    dword r (k+28) 11 = BitVec.ofNat 32 (tcpCount f) ∧
    (dword r (k+28) 8 = 0 ↔ headerOk cfg f = true) := by
  have tr0 : Trace r k k noneAt := .refl
  have m1 := (src.read tr0).frame.byte 16 (by omega)
  have s1 := op207643 o h (a := here fp 16)
    (by rw [si] <;> rfl) m1.backed m1.val
  have tr1 := s1.trace
  have s2 := op207647 o s1.dest
  have tr2 := tr1.trans s2.trace
  have m3 := (src.read tr2).frame.byte 17 (by omega)
  have s3 := op20764a o s2.dest (a := here fp 17)
    (by rw [s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m3.backed m3.val
  have tr3 := tr2.trans s3.trace
  have s4 := op20764e o s3.dest
  have tr4 := tr3.trans s4.trace
  have s5 := op207650 o s4.dest
  have tr5 := tr4.trans s5.trace
  have s6 := op207653 o s5.dest
  have tr6 := tr5.trans s6.trace
  have s7 := op207657 o s6.dest
  have tr7 := tr6.trans s7.trace
  have s8 := op20765a o s7.dest
  have tr8 := tr7.trans s8.trace
  have s9 := op20765d o s8.dest
  have tr9 := tr8.trans s9.trace
  have s10 := op207661 o s9.dest
  have tr10 := tr9.trans s10.trace
  have s11 := op207663 o s10.dest
  have tr11 := tr10.trans s11.trace
  have s12 := op207665 o s11.dest
  have tr12 := tr11.trans s12.trace
  have s13 := op207668 o s12.dest
  have tr13 := tr12.trans s13.trace
  have s14 := op20766b o s13.dest
  have tr14 := tr13.trans s14.trace
  have s15 := op20766f o s14.dest
  have tr15 := tr14.trans s15.trace
  have s16 := op207672 o s15.dest
  have tr16 := tr15.trans s16.trace
  have s17 := op207675 o s16.dest
  have tr17 := tr16.trans s17.trace
  have s18 := op207678 o s17.dest
  have tr18 := tr17.trans s18.trace
  have m19 := (src.read tr18).frame.byte 46 (by omega)
  have s19 := op20767b o s18.dest (a := here fp 46)
    (by rw [s18.other 6 (by decide), s17.other 6 (by decide), s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide), s12.other 6 (by decide), s11.other 6 (by decide)]
        rw [s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide), s4.other 6 (by decide), s3.other 6 (by decide)]
        rw [s2.other 6 (by decide), s1.other 6 (by decide), si] <;> rfl) m19.backed m19.val
  have tr19 := tr18.trans s19.trace
  have s20 := op20767f o s19.dest
  have tr20 := tr19.trans s20.trace
  have s21 := op207682 o s20.dest
  have tr21 := tr20.trans s21.trace
  have s22 := op207685 o s21.dest
  have tr22 := tr21.trans s22.trace
  have s23 := op207688 o s22.dest
  have tr23 := tr22.trans s23.trace
  have s24 := op20768b o s23.dest
  have tr24 := tr23.trans s24.trace
  have s25 := op20768e o s24.dest
  have tr25 := tr24.trans s25.trace
  have s26 := op207691 o s25.dest
  have tr26 := tr25.trans s26.trace
  have s27 := op207693 o s26.dest
  have tr27 := tr26.trans s27.trace
  have s28 := op207696 o s27.dest
  have tr28 := tr27.trans s28.trace
  have cnt : dword r (k+18) 11 = BitVec.ofNat 32 (tcpCount f) := by
    unfold dword
    rw [s18.val, s17.val, s17.other 11 (by decide), s16.val, s16.other 11 (by decide), s15.val, s15.other 11 (by decide), s14.val]
    rw [s13.other 9 (by decide), s12.other 9 (by decide), s11.other 9 (by decide), s10.other 9 (by decide), s9.other 9 (by decide), s8.other 9 (by decide), s7.other 9 (by decide), s6.other 9 (by decide)]
    rw [s5.val, s4.val, s3.other 0 (by decide), s3.val, s2.val, s1.val]
    simp only [narrow32,BitVec.setWidth_eq,sum32]
    rw [pair f 16,widened]
    have e := clampEq (loadBe16 f 16)
    simp only [BitVec.sub_eq_add_neg] at e ⊢
    exact e
  refine ⟨s28.dest,tr28,?_,?_,?_,?_,?_⟩
  · rw [s28.other 6 (by decide), s27.other 6 (by decide), s26.other 6 (by decide), s25.other 6 (by decide), s24.other 6 (by decide), s23.other 6 (by decide), s22.other 6 (by decide), s21.other 6 (by decide)]
    rw [s20.other 6 (by decide), s19.other 6 (by decide), s18.other 6 (by decide), s17.other 6 (by decide), s16.other 6 (by decide), s15.other 6 (by decide), s14.other 6 (by decide), s13.other 6 (by decide)]
    rw [s12.other 6 (by decide), s11.other 6 (by decide), s10.other 6 (by decide), s9.other 6 (by decide), s8.other 6 (by decide), s7.other 6 (by decide), s6.other 6 (by decide), s5.other 6 (by decide)]
    rw [s4.other 6 (by decide), s3.other 6 (by decide), s2.other 6 (by decide), s1.other 6 (by decide), si]
  · rw [s28.other 2 (by decide), s27.other 2 (by decide), s26.other 2 (by decide), s25.other 2 (by decide), s24.other 2 (by decide), s23.other 2 (by decide), s22.other 2 (by decide), s21.other 2 (by decide)]
    rw [s20.other 2 (by decide), s19.other 2 (by decide), s18.other 2 (by decide), s17.other 2 (by decide), s16.other 2 (by decide), s15.other 2 (by decide), s14.other 2 (by decide), s13.other 2 (by decide)]
    rw [s12.other 2 (by decide), s11.other 2 (by decide), s10.other 2 (by decide), s9.other 2 (by decide), s8.other 2 (by decide), s7.other 2 (by decide), s6.other 2 (by decide), s5.other 2 (by decide)]
    rw [s4.other 2 (by decide), s3.other 2 (by decide), s2.other 2 (by decide), s1.other 2 (by decide), len]
  · rw [s28.other 4 (by decide), s27.other 4 (by decide), s26.other 4 (by decide), s25.other 4 (by decide), s24.other 4 (by decide), s23.other 4 (by decide), s22.other 4 (by decide), s21.other 4 (by decide)]
    rw [s20.other 4 (by decide), s19.other 4 (by decide), s18.other 4 (by decide), s17.other 4 (by decide), s16.other 4 (by decide), s15.other 4 (by decide), s14.other 4 (by decide), s13.other 4 (by decide)]
    rw [s12.other 4 (by decide), s11.other 4 (by decide), s10.other 4 (by decide), s9.other 4 (by decide), s8.other 4 (by decide), s7.other 4 (by decide), s6.other 4 (by decide), s5.other 4 (by decide)]
    rw [s4.other 4 (by decide), s3.other 4 (by decide), s2.other 4 (by decide), s1.other 4 (by decide)]
  · unfold dword
    rw [s28.other 11 (by decide), s27.other 11 (by decide), s26.other 11 (by decide), s25.other 11 (by decide), s24.other 11 (by decide), s23.other 11 (by decide), s22.other 11 (by decide), s21.other 11 (by decide)]
    rw [s20.other 11 (by decide), s19.other 11 (by decide)]
    exact cnt
  · unfold dword at cnt checks ⊢
    rw [s28.val, s27.val, s27.other 8 (by decide), s26.val, s26.other 8 (by decide), s25.other 0 (by decide), s25.val, s25.other 8 (by decide)]
    rw [s24.val, s24.other 8 (by decide), s24.other 11 (by decide), s23.other 0 (by decide), s23.val, s23.other 11 (by decide), s22.other 0 (by decide), s22.val]
    rw [s22.other 8 (by decide), s22.other 11 (by decide), s21.other 0 (by decide), s21.val, s21.other 8 (by decide), s21.other 11 (by decide), s20.val, s20.other 8 (by decide)]
    rw [s20.other 11 (by decide), s19.val, s19.other 8 (by decide), s19.other 11 (by decide)]
    simp only [narrow32,BitVec.setWidth_eq,sum32]
    rw [cnt,offset,scaled]
    rw [s18.other 8 (by decide), s17.other 8 (by decide), s16.other 8 (by decide), s15.other 8 (by decide), s14.other 8 (by decide), s13.val, s12.val, s12.other 8 (by decide)]
    rw [s11.val, s11.other 8 (by decide), s10.val, s10.other 1 (by decide), s10.other 8 (by decide), s9.val, s9.other 2 (by decide), s9.other 8 (by decide)]
    rw [s8.other 2 (by decide), s8.val, s8.other 9 (by decide), s7.val, s7.other 2 (by decide), s7.other 8 (by decide), s7.other 9 (by decide), s6.val]
    rw [s6.other 2 (by decide), s6.other 8 (by decide), s6.other 9 (by decide), s5.other 2 (by decide), s5.other 8 (by decide), s5.val, s4.val, s4.other 2 (by decide)]
    rw [s4.other 8 (by decide), s3.other 0 (by decide), s3.val, s3.other 2 (by decide), s3.other 8 (by decide), s2.val, s2.other 2 (by decide), s2.other 8 (by decide)]
    rw [s1.val, s1.other 2 (by decide), s1.other 8 (by decide), len]
    simp only [narrow32,BitVec.setWidth_eq,sum32,truncNat]
    rw [pair f 16,widened]
    have e := lengthMask f (dword r k 8) bound
    simp only [headerOk,Bool.and_eq_true,decide_eq_true_eq,← checks]
    refine Iff.trans ?_ e
    unfold sign
    rw [Nat.add_comm 14,BitVec.ofNat_add]
    simp only [BitVec.sub_eq_add_neg]
    rfl

end Rx
end Net
end JobChannel.HTTPS.Agent.Low
