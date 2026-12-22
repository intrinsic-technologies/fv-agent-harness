import Harness.Proofs.PipeQueueCursor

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

structure Window (r : KernelRun) (k n : Nat) (d : Pipe) : Prop where
  frames : Frames r k n
  live : (record r k n d).lost = none
  sync : InSync r k n d
  area : Area (r.state (k+n)).cpu.external d

theorem Window.move (w : Window r k n d) (range : Low.Still r (k+n) (k+t)) :
    Window r k t d := by
  have gap := Waits.plain w.frames range
  exact ⟨gap.frames,gap.live w.live,w.sync.move gap (range.frame.head d),w.area.move range.frame⟩

theorem Window.bound (w : Window r k n d) : (slot r k n d).buffer.used ≤ chunkMax :=
  ((w.frames.valid d).1 w.live).2

structure WriteReady (r : KernelRun) (k n : Nat) (root : Word) (d : Pipe) (len : Nat) : Prop
    extends Window r k n d where
  space : (slot r k n d).buffer.used + len ≤ chunkMax
  pos : 0 < len
  dest : Reached r (k+n) root 0x202872
  count : reg (stage r (k+n)) 3 = num len
  ring : reg (stage r (k+n)) 14 = stride d

structure ReadReady (r : KernelRun) (k n : Nat) (root : Word) (d : Pipe) (len : Nat) : Prop
    extends Window r k n d where
  ready : len ≤ (slot r k n d).buffer.used
  pos : 0 < len
  dest : Reached r (k+n) root 0x202605
  count : reg (stage r (k+n)) 3 = num len
  ring : reg (stage r (k+n)) 13 = stride d

theorem ReadReady.load (s : ReadReady r k n root d len) (o : Ordinary r) :
    Low.Still r (k+n) (k+(n+3)) ∧ ReceiveStart r k (n+3) root d len := by
  have get := Low.readHeadIn o s.dest (by rw [s.ring,Low.headerAt]) s.area.stage.head.toBacked
  have zero := Low.zeroReceive o get.dest
  have pad := Low.padRead o zero.dest
  have stable := get.still.trans (zero.still.trans pad.still)
  have w := s.toWindow.move (t := n+3) stable
  refine ⟨stable,w.frames,w.live,?_,s.pos,w.area,pad.dest,?_,?_,?_,?_⟩
  · exact Nat.le_trans s.ready (Nat.le_of_eq (stable.frame.used d).symm)
  · erw [pad.regs,zero.other 0 (by decide),get.val,loadHeadValue s.area]
    exact congrArg num ((stable.frame.head d).symm.trans w.sync)
  · erw [pad.regs,zero.other 3 (by decide),get.other 3 (by decide),s.count]
  · erw [pad.regs,zero.other 13 (by decide),get.other 13 (by decide),s.ring]
  · erw [pad.regs,zero.val]; rfl

theorem WriteReady.load (s : WriteReady r k n root d len) (o : Ordinary r) :
    Low.Still r (k+n) (k+(n+6)) ∧
    reg (stage r (k+(n+6))) 4 = reg (stage r (k+n)) 4 ∧ Upper r (k+n) (k+(n+6)) ∧ SendStart r k (n+6) root d len := by
  have set := Low.sendCountPtr o s.dest
  have ptr := set.val.trans (by rw [s.ring,Low.countAt] : _ = base d + 16)
  have first := s.area.move set.below
  have count := Low.readCount o set.dest (by rw [ptr]; exact BitVec.add_zero _)
    first.stage.count.toBacked
  have second := first.move count.below
  have get := Low.readHeadOut o count.dest
    (by rw [count.other 14 (by decide),set.other 14 (by decide),s.ring,Low.headerAt])
    second.stage.head.toBacked
  have add := Low.setTail o get.dest
  have zero := Low.zeroSend o add.dest
  have pad := Low.padSend o zero.dest
  have rest := get.still.trans (add.still.trans (zero.still.trans pad.still))
  have later := count.still.trans rest
  have stable := set.still.trans later
  have w := s.toWindow.move (t := n+6) stable
  have used : reg (stage r (k+n+2)) 1 = num (slot r k (n+6) d).buffer.used :=
    count.val.trans ((loadCountValue first).trans (congrArg num (later.frame.used d).symm))
  have head : reg (stage r (k+n+3)) 2 = num (current r k (n+6) d).head :=
    get.val.trans ((loadHeadValue second).trans
      (congrArg num ((rest.frame.head d).symm.trans w.sync)))
  have tail : (current r k (n+6) d).head + (slot r k (n+6) d).buffer.used ≤ 16384 := by
    have h := currentBounded w.frames w.live
    have left := h.1
    have right := w.bound
    unfold chunkMax at left right
    omega
  refine ⟨stable,?_,?_,w.frames,w.live,?_,s.pos,w.area,pad.dest,?_,?_,?_,?_,?_,?_⟩
  · erw [pad.regs,zero.other 4 (by decide),add.other 4 (by decide),
      get.other 4 (by decide),count.other 4 (by decide),set.other 4 (by decide)]
  · intro j hj
    obtain ⟨s0,s1,s2,s6,_,_⟩ := upper_regs j hj
    erw [pad.regs,zero.other j s6,add.other j s2,get.other j s2,count.other j s1,set.other j s0]
  · have eq : (slot r k (n+6) d).buffer.used = (slot r k n d).buffer.used := stable.frame.used d
    rw [eq]; exact s.space
  · erw [pad.regs,zero.other 0 (by decide),add.other 0 (by decide),
      get.other 0 (by decide),count.other 0 (by decide),ptr]
  · erw [pad.regs,zero.other 1 (by decide),add.other 1 (by decide),get.other 1 (by decide),used]
  · erw [pad.regs,zero.other 2 (by decide),add.val,lo,lo,get.other 1 (by decide),used,head]
    exact Low.sum32 tail
  · erw [pad.regs,zero.other 3 (by decide),add.other 3 (by decide),
      get.other 3 (by decide),count.other 3 (by decide),set.other 3 (by decide),s.count]
  · erw [pad.regs,zero.other 14 (by decide),add.other 14 (by decide),
      get.other 14 (by decide),count.other 14 (by decide),set.other 14 (by decide),s.ring]
  · erw [pad.regs,zero.val]; rfl

end JobChannel.HTTPS.Agent.Pipes
