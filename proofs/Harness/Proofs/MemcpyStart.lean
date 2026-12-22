import Harness.Proofs.ByteLoop
import Harness.Proofs.TransferTableOps
import Harness.Proofs.TransferRangeOps
import Harness.Proofs.PipeStackReservation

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
variable {sp ret : Word}

theorem memcpyStart (o : Ordinary r) (h : Reached r k root 0x206e61) (nz : reg (stage r k) 2 ≠ 0) :
    Block r k 6 root 0x206e70 [0,1,5] ∧
      reg (stage r (k+6)) 5 = reg (stage r k) 4 ∧ reg (stage r (k+6)) 0 = reg (stage r k) 7 ∧ reg (stage r (k+6)) 1 = 0 := by
  have h1 := op5922 o (p := 0x206e61) h (by constructor; decide; decide; kernel_rfl)
  have h2 := op6e64 o (p := 0x206e64) h1.dest (by constructor; decide; decide; kernel_rfl)
  obtain ⟨h3,f3⟩ := testDx o (p := 0x206e67) h2.dest (by constructor; decide; decide; kernel_rfl)
  have cond4 : cc (stage r (k+3)) 4 = false := by rw [f3,h2.other 2 (by decide),h1.other 2 (by decide),decide_eq_false nz]
  have h4 := cond8 o (p := 0x206e6a) h3.dest 4 0x14 false cond4 (by constructor; decide; decide; kernel_rfl) (by decide)
  have h5 := op6e6c o (p := 0x206e6c) h4.dest (by constructor; decide; decide; kernel_rfl)
  have h6 := alignBytes o (p := 0x206e6e) h5.dest (by constructor; decide; decide; kernel_rfl)
  refine ⟨⟨(((h1.still.trans h2.still).trans h3.still).trans ((h4.still.trans h5.still).trans h6.still)),h6.dest,?_⟩,?_,?_,?_⟩
  · intro r nr
    rw [h6.regs r,
        h5.other r (fun e => nr (by rw [e]; decide)),
        h4.regs r,
        h3.regs r,
        h2.other r (fun e => nr (by rw [e]; decide)),
        h1.other r (fun e => nr (by rw [e]; decide))]
  · rw [h6.regs 5,h5.other 5 (by decide),h4.regs 5,h3.regs 5,h2.other 5 (by decide),h1.val]
  · rw [h6.regs 0,h5.other 0 (by decide),h4.regs 0,h3.regs 0,h2.val,h1.other 7 (by decide)]
  · rw [h6.regs 1,h5.val]

theorem Place.away (a : Place x) (lo : 0x1200000 ≤ x.toNat) (hi : x.toNat < 0x1600000) :
    False := by unfold Place at a; omega

theorem Range.away (a : Range mem dst len) (lo : 0x1200000 ≤ x.toNat)
    (hi : x.toNat < 0x1600000) : ¬ Seen dst len x := by
  rintro ⟨j,hj,rfl⟩
  exact (a.place j hj).away lo hi

theorem Flow.away (h : Flow r k l (StackPart sp))
    (bound : sp.toNat ≤ 0x1600000) (hx : Place x) :
    (r.state l).cpu.external[x]? = (r.state k).cpu.external[x]? :=
  h.frame x hx.protectedByte (fun hit => hx.away hit.1 (Nat.lt_of_lt_of_le hit.2 bound))

theorem Moved.above (a : Moved r k l src dst len (StackPart sp))
    (b : Batch (r.state k).cpu.external src dst len)
    (lo : 0x1200000 ≤ sp.toNat) :
    Above (r.state l).cpu.external (r.state k).cpu.external sp := by
  intro x hx top
  apply a.flow.frame x (.inl top)
  exact fun bad => bad.elim (fun h => Nat.not_lt_of_ge hx h.2)
    (b.target.away (by omega) top)

theorem Moved.only (a : Moved r k l src dst len (fun _ => False))
    (b : Batch (r.state k).cpu.external src dst len)
    (lo : 0x1200000 ≤ sp.toNat) :
    Above (r.state l).cpu.external (r.state k).cpu.external sp := by
  intro x hx top
  apply a.flow.frame x (.inl top)
  exact fun bad => bad.elim id (b.target.away (by omega) top)

theorem Moved.weaken (a : Moved r k l src dst len P) (inc : ∀ x, P x → Q x) :
    Moved r k l src dst len Q :=
  ⟨a.flow.allow fun x h => h.imp_left (inc x),a.copied⟩

theorem Moved.before (a : Moved r l u src dst len (StackPart sp))
    (b : Batch (r.state k).cpu.external src dst len) (front : Flow r k l (StackPart sp))
    (bound : sp.toNat ≤ 0x1600000) : Moved r k u src dst len (StackPart sp) :=
  ⟨(front.allow fun _ => Or.inl).trans a.flow,fun j lt =>
    (a.copied j lt).trans (front.away bound (b.source.place j lt))⟩

theorem Moved.after (a : Moved r k l src dst len (StackPart sp))
    (b : Batch (r.state k).cpu.external src dst len) (back : Flow r l u (StackPart sp))
    (bound : sp.toNat ≤ 0x1600000) : Moved r k u src dst len (StackPart sp) :=
  ⟨a.flow.trans (back.allow fun _ => Or.inl),fun j lt =>
    (back.away bound (b.target.place j lt)).trans (a.copied j lt)⟩

theorem stackBelow (room : Cell mem (sp-8)) : (sp-8).toNat + 8 = sp.toNat := by
  rw [←stepUp room,BitVec.sub_add_cancel]

end Direct
end JobChannel.HTTPS.Agent.Low
