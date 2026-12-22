import Harness.Proofs.PipeWriteCommit
import Harness.Proofs.PipeReadSnapshot
import Harness.Proofs.PipeLoopAlignment

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Pipes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout X86Proofs
open _root_.JobChannel.Harness Harness.Spec.Runtime
open Low (Word)
variable {d e : Pipe} {j : Journal} {r : KernelRun} {k n i t : Nat} {m m' : Ram}
  {p a x : Word} {v : BitVec n}
open Low (stage Reached reg lo num stride Ordinary)
variable {root q : Word} {l u : Nat} {b : UInt8} {data : Bytes}

variable {len : Nat}

def InSync (r : KernelRun) (k n : Nat) (d : Pipe) :=
  (slot r k n d).buffer.head = (current r k n d).head

theorem InSync.bounded (sync : InSync r k n d) :
    (slot r k n d).buffer.head < chunkMax := by rw [sync]; exact Nat.mod_lt _ (by decide)

theorem Waits.head (h : Waits r k n t) (d : Pipe) :
    (current r k t d).head = (current r k n d).head :=
  congrArg Journal.front (h.same d)

theorem Waits.live (h : Waits r k n t) (active : (record r k n d).lost = none) :
    (record r k t d).lost = none := by rw [h.same,active]

theorem InSync.move (sync : InSync r k n d) (gap : Waits r k n t)
    (head : (slot r k t d).buffer.head = (slot r k n d).buffer.head) :
    InSync r k t d := head.trans (sync.trans (gap.head d).symm)

theorem Published.synced (h : Published r k n t root d len) (sync : InSync r k n d) :
    InSync r k (t+1) d := by
  unfold InSync
  rw [h.head,sync]
  change (taken r k n d).length % chunkMax = (taken r k (t+1) d).length % chunkMax
  rw [h.exact.2]

theorem Waits.peek (gap : Waits r k n t)
    (cells : ∀ i < chunkMax, (slot r k t d).buffer.atIndex i =
      (slot r k n d).buffer.atIndex i) (len : Nat) :
    (current r k t d).peek len = (current r k n d).peek len := by
  have all : Same (current r k n d) (current r k t d) len :=
    fun i _ => cells _ ((current r k n d).in_range i)
  exact all.peek (gap.head d).symm

theorem Below.block (eq : Below (r.state t).cpu.external (r.state n).cpu.external)
    (cap : len ≤ chunkMax) : block r t len = block r n len := by
  unfold Pipes.block
  apply congrArg List.ofFn
  funext i
  exact eq.scratch (Nat.lt_of_lt_of_le i.isLt cap)

theorem loadCountValue (h : Area (r.state k).cpu.external d) :
    (memLoad (stage r k).external (base d + 16) 32).setWidth 64 =
      num (sampleAt r k d).buffer.used :=
  Low.wordNum h.stage.count.toBacked

theorem loadHeadValue (h : Area (r.state k).cpu.external d) :
    (memLoad (stage r k).external (base d + 12) 32).setWidth 64 =
      num (sampleAt r k d).buffer.head :=
  Low.wordNum h.stage.head.toBacked

end JobChannel.HTTPS.Agent.Pipes
