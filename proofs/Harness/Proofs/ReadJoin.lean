import Harness.Proofs.PipeMemoryFrames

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

structure CopyGap (r : KernelRun) (l u : Nat) (root : Word) : Prop where
  over : Over r l u
  dest : Reached r u root 0x20264f
  addr : reg (stage r u) 12 = reg (stage r l) 12
  count : reg (stage r u) 3 = reg (stage r l) 3

theorem Staged.join (a : Staged r k n t root d len) (s : ReadEntry r k n root d len)
    (o : Ordinary r) (gap : CopyGap r (k+t) (k+u) root) :
    Consumed r k n (u+4) root d len ∧
    read r k (u+4) d = block r (k+t) len := by
  have stable := gap.over.frame
  have wait := a.prior.trans (gap.over.wait a.frames)
  have used := (stable.used d).trans a.used
  have same : ∀ j < chunkMax, (slot r k u d).buffer.atIndex j =
      (slot r k n d).buffer.atIndex j := fun j hj => (stable.cell d hj).trans (a.cells j hj)
  have moved : ReadCopied r k u root d len :=
    ⟨a.toWindow.over gap.over,Nat.le_trans s.ready (Nat.le_of_eq used.symm),
      gap.dest,gap.count.trans a.count,gap.addr.trans a.addr⟩
  have event := moved.complete o
  have body := wait.peek same len
  have loss := event.loss
  rw [body] at loss
  have cursor : (current r k u d).index len = (current r k n d).index len :=
    wait.index_eq d len
  exact ⟨⟨wait.trans event.prior,event.quiet,loss,event.dest,event.count,event.area,
    event.head.trans cursor,event.used.trans (congrArg (· - len) used)⟩,
    loss.read_eq.trans a.bytes.symm⟩

theorem ReadEntry.complete (s : ReadEntry r k n root d len) (o : Ordinary r)
    (gap : CopyGap r (k+(n+4+7*len)) (k+u) root) :
    Consumed r k n (u+4) root d len ∧
      read r k (u+4) d = block r (k+(n+4+7*len)) len :=
  (s.staged o).join s o gap

theorem Waits.user {j : Fin 16} (ok : Frames r k n) (kernel : Kernel) (proof : Device.Confined)
    (h : Device.User r (k+n) j) : Waits r k n (n+1) := by
  refine (Waits.refl ok).add (Idle.user ok proof h) ⟨?_⟩
  intro σ m act sync env empty count
  exact h.driven kernel proof sync env empty count

end JobChannel.HTTPS.Agent.Pipes
