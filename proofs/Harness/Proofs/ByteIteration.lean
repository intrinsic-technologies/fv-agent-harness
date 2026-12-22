import Harness.Proofs.CopyByte
import Harness.Proofs.TransferMemcpyOps

set_option autoImplicit false
set_option maxHeartbeats 1400000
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

namespace Direct
open X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
variable {pa va : Word} {mem : Ram}
open Pipes
variable {l u : Nat} {P Q : Word → Prop} {w z : Word}
open Loop Transfer
variable {src dst : Nat → Word} {len : Nat} {y : Word}

structure Range (m : Ram) (src : Nat → Word) (len : Nat) : Prop where
  place : ∀ i < len, Place (src i)
  present : ∀ i < len, (m[src i]?).isSome
  linear : ∀ i < len, virtualAt (src 0) + num i = virtualAt (src i)

structure Batch (m : Ram) (src dst : Nat → Word) (len : Nat) : Prop where
  source : Range m src len
  target : Range m dst len
  separate : ∀ i < len, ∀ j < len, src i ≠ dst j
  unique : ∀ i < len, ∀ j < len, dst i = dst j → i = j

theorem Range.grow (a : Range (r.state k).cpu.external src len) (h : Flow r k l P) :
    Range (r.state l).cpu.external src len :=
  ⟨a.place,fun j lt => h.live _ (a.place j lt).protectedByte (a.present j lt),a.linear⟩

theorem Batch.grow (a : Batch (r.state k).cpu.external src dst len) (h : Flow r k l P) :
    Batch (r.state l).cpu.external src dst len :=
  ⟨a.source.grow h,a.target.grow h,a.separate,a.unique⟩

theorem Place.noTable (a : Place x) (t : TableBytes c6iMetalLayout x) : False := by
  have low : 0x1a00000 ≤ x.toNat := t.1
  have high : x.toNat < 0x21a00000 := t.2
  unfold Place at a
  omega

def loopPc (i len : Nat) : Word := if i < len then 0x206e70 else 0x206e80

structure Progress (r : KernelRun) (k l : Nat) (root : Word) (i len : Nat) : Prop where
  dest : Reached r l root (loopPc i len)
  val : reg (stage r l) 1 = num i
  regs : ∀ j, j ≠ 1 → j ≠ 7 → reg (stage r l) j = reg (stage r k) j

theorem byteStep (o : Ordinary r) (h : Reached r k root 0x206e70) (map : Mapped r k root)
    (batch : Batch (r.state k).cpu.external src dst len)
    (ax : reg (stage r k) 0 = virtualAt (dst 0)) (si : reg (stage r k) 6 = virtualAt (src 0))
    (cx : reg (stage r k) 1 = num i) (dx : reg (stage r k) 2 = num len)
    (lt : i < len) (cap : len ≤ 4096) :
    Progress r k (k+5) root (i+1) len ∧ Flow r k (k+5) (fun x => x = dst i) ∧
      (r.state (k+5)).cpu.external[dst i]? = (r.state k).cpu.external[src i]? := by
  have a := pair o h map (batch.source.place i lt) (batch.target.place i lt)
    (by rw [input,si,cx,batch.source.linear i lt])
    (by rw [output,ax,cx,batch.target.linear i lt])
    (batch.source.present i lt) (batch.target.present i lt)
  have d := op6e78 o a.dest (by constructor; decide; decide; kernel_rfl)
  obtain ⟨e,fl⟩ := op6e7b o d.dest (by constructor; decide; decide; kernel_rfl)
  have next : reg (stage r (k+3)) 1 = num (i+1) := by
    rw [d.val,a.regs 1 (by decide),cx,num_inc]
  have go : cc (stage r (k+4)) 5 = decide (i+1 < len) := by
    rw [cc,fl,cmpNe,next,d.other 2 (by decide),a.regs 2 (by decide),dx,
      num_small (by omega),num_small (by omega),Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    omega
  have f := Loop.branch (p := 0x206e7e) o e.dest 0xf0 _ go (by constructor; decide; decide; kernel_rfl) (by decide)
  have rest : Flow r (k+2) (k+5) (fun _ => False) :=
    Flow.plain (d.still.trans (e.still.trans f.still))
  refine ⟨⟨?_,?_,?_⟩,a.flow.trans (rest.allow fun _ => False.elim),?_⟩
  · simpa only [loopPc,decide_eq_true_eq] using
      (show Reached r (k+5) root (if decide (i+1 < len) then 0x206e70 else 0x206e80) from f.dest)
  · rw [f.regs,e.regs,next]
  · intro j n1 n7
    rw [f.regs,e.regs,d.other j n1,a.regs j n7]
  · exact (rest.frame _ (batch.target.place i lt).protectedByte id).trans a.copied

end Direct
end JobChannel.HTTPS.Agent.Low
