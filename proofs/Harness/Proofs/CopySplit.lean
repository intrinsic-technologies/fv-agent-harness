import Harness.Proofs.CopyConcat
import Harness.Proofs.CopySetup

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

open X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
variable {u l j pos : Nat} {mem mem' : Ram} {buf : Word}
variable {who : Fin 16} {live : Present}
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Over Static Above)
open JobChannel.HTTPS.Agent.Low.Direct (atOffset)
variable {d : Bool} {sp ret hub : Word}
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Moved Mapped Place virtualAt stackBelow)
variable {entry : Nat} {src dst : Nat → Word}
open JobChannel.HTTPS.Agent.Low.Direct (rest directOffset)

theorem secondSize (sp : Span live buf.toNat n) (cap : n ≤ 4096)
    (lt : chunk buf n < n) :
    chunk (buf + num (chunk buf n)) (n - chunk buf n) = n - chunk buf n := by
  have endPos := advancedVA sp lt
  unfold chunk at *
  omega

theorem linearOffset (who : Fin 16) (sp : Span live buf.toNat n) (lt : i < n) :
    virtualAt (userAt (homeOf who) buf) + num i = virtualAt (userAt (homeOf who) (buf + num i)) := by
  have first : IsMapped live buf.toNat := by simpa using sp 0 (by omega)
  have lo := Nat.not_lt_of_ge (placeUser who first).1
  have lo' := Nat.not_lt_of_ge (placeUser who (mappedAfter sp lt)).1
  simp only [virtualAt,lo,lo',↓reduceIte]
  have add : userAt (homeOf who) (buf + num i) = userAt (homeOf who) buf + num i := by
    rw [userAt,advancedVA sp lt,offset _ first.1]
    rfl
  rw [add,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm directOffset]

theorem nextBegins (sp : Span live buf.toNat n) (lt : i < n) (b : Batch mem src dst n)
    (a : Begins d (userAt (homeOf who) buf) hub src dst) :
    Begins d (userAt (homeOf who) (buf+num i)) (hub+num i) (rest src i) (rest dst i) := by
  constructor
  · rw [rest,Nat.add_zero,←b.source.linear i lt,a.source,←linearOffset who sp lt]
    split <;> rfl
  · rw [rest,Nat.add_zero,←b.target.linear i lt,a.target,←linearOffset who sp lt]
    split <;> rfl

theorem sparseAfter (mv : Moved r k l src dst n (StackPart sp))
    (b : Batch (r.state k).cpu.external src dst n)
    (bound : sp.toNat ≤ 0x1600000) (s : Sparse (homeOf who) live (r.state k).cpu.external) :
    Sparse (homeOf who) live (r.state l).cpu.external := by
  apply s.preserved
  intro x ht
  change (homeOf who).root ≤ x.toNat/4096 ∧ x.toNat/4096 < (homeOf who).root+35 at ht
  have := ptRange who
  apply mv.table b bound
  change 0x1a00000 ≤ x.toNat ∧ x.toNat < 0x21a00000
  omega

theorem keepMap (mv : Moved r k l src dst n (StackPart sp))
    (b : Batch (r.state k).cpu.external src dst n) (bound : sp.toNat ≤ 0x1600000)
    (map : Direct.Mapped r k root) : Direct.Mapped r l root := by
  refine mv.mapped b map ?_
  intro x hx hh
  have low : 0x1a00000 ≤ x.toNat := hx.1
  have := hh.2
  omega

end Transfer
end JobChannel.HTTPS.Agent.Low
