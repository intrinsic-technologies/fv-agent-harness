import Harness.Proofs.CopyChunk
import Harness.Proofs.CopyResolve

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
open JobChannel.HTTPS.Agent.Low.Direct (atLoop)
variable {d : Bool} {sp ret hub : Word}
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Moved Mapped Place virtualAt stackBelow)
variable {entry : Nat} {src dst : Nat → Word}

structure Begins (d : Bool) (buf hub : Word) (src dst : Nat → Word) : Prop where
  source : virtualAt (src 0) = if d then hub else virtualAt buf
  target : virtualAt (dst 0) = if d then virtualAt buf else hub

theorem prepare (o : Ordinary r) (cur : Cursor r k root who d buf hub n)
    (words : BulkRow who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (mapped : IsMapped live buf.toNat) (pos : 0 < n) (cap : n ≤ 4096)
    (beginAt : Begins d (userAt (homeOf who) buf) hub src dst) :
    CopyPhase r k (k+60) root (atLoop d 0x205a47) ∧
      reg (stage r (k+60)) 12 = userAt (homeOf who) buf ∧
      reg (stage r (k+60)) 13 = num (chunk buf n) ∧
      reg (stage r (k+60)) 2 = num (chunk buf n) ∧
      reg (stage r (k+60)) 7 = virtualAt (dst 0) ∧
      reg (stage r (k+60)) 6 = virtualAt (src 0) := by
  obtain ⟨phase,pa⟩ := resolve o cur words sparse mapped pos cap
  obtain ⟨e,size,dx,usr,bounce⟩ := chunkArgs o phase.dest pa
    ((phase.kept (userReg d) (by cases d <;> decide)).trans cur.bx)
    ((phase.kept 3 (by decide)).trans cur.left)
    ((phase.kept (bounceReg d) (by cases d <;> decide)).trans cur.buffer) cap
  have flow := phase.flow.trans (.plain e.still)
  have top := cur.idx.hi
  refine ⟨⟨e.dest,flow,stackHigh flow (by omega),?_⟩,(e.kept 12 (by decide)).trans pa,size,dx,?_,?_⟩
  · intro j hj
    exact (e.kept j (by rcases hj with rfl|rfl|rfl|rfl|rfl <;> decide)).trans (phase.kept j hj)
  · rw [beginAt.target]
    cases d <;> simp only [Bool.false_eq_true,↓reduceIte] at usr bounce ⊢
    · exact bounce
    · exact usr
  · rw [beginAt.source]
    cases d <;> simp only [Bool.false_eq_true,↓reduceIte] at usr bounce ⊢
    · exact usr
    · exact bounce

end Transfer
end JobChannel.HTTPS.Agent.Low
