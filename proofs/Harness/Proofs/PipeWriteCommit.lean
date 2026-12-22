import Harness.Proofs.PipeWriteLoop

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

structure Published (r : KernelRun) (k n t : Nat) (root : Word) (d : Pipe) (len : Nat) : Prop where
  prior : Waits r k n t
  quiet : Low.NoIssue r (k+t)
  gain : Change r k t d (block r (k+n) len) []
  dest : Reached r (k+(t+1)) root 0x2028b6
  count : reg (stage r (k+(t+1))) 3 = num len
  area : Area (r.state (k+(t+1))).cpu.external d
  head : (slot r k (t+1) d).buffer.head = (slot r k n d).buffer.head
  used : (slot r k (t+1) d).buffer.used = (slot r k n d).buffer.used + len
  frame : Intact r (k+n) (k+(t+1))
  preserved : Upper r (k+n) (k+(t+1))

theorem After.countHead {w : BitVec 32} (h : After r k (base d + 16) w) :
    (sampleAt r (k+1) d).buffer.head = (sampleAt r k d).buffer.head := by
  have bd := baseLow d
  have head := headVal d
  have count := countVal d
  exact congrArg UInt32.toNat (h.wordApart (x := base d+12) (by omega) (by omega) (by omega))

theorem Sending.body (s : Sending r k n t root d len len)
    (pre : Waits r k n u) (eq : Below (r.state (k+u)).cpu.external (r.state (k+t)).cpu.external) :
    bytes (current r k u d) (slot r k u d).buffer.used len = block r (k+n) len := by
  have used : (slot r k u d).buffer.used = (slot r k n d).buffer.used :=
    (eq.used d).trans s.used
  rw [used]
  unfold bytes block
  apply congrArg List.ofFn
  funext j
  rw [pre.index_eq]
  exact (eq.cell d (tailIndex_lt r k n d j.val)).trans (s.cells j.val j.isLt)

theorem Sending.publish (a : Sending r k n t root d len len)
    (o : Ordinary r) (s : SendStart r k n root d len) :
    Published r k n (t+1) root d len := by
  have h := a.dest
  rw [Low.Loop.pc,ite_eq_right (Nat.lt_irrefl _)] at h
  have add := Low.addCount o h
  have intact := add.still
  have avail := a.area.move add.below
  have put := storeCount o add.dest avail ((add.other 0 (by decide)).trans a.addr)
  have pause := a.wait.trans (Waits.plain (l := t+1) a.wait.frames intact)
  have size : (slot r k (t+1) d).buffer.used = (slot r k n d).buffer.used :=
    (add.below.used d).trans a.used
  have bound : (slot r k n d).buffer.used + len ≤ 16384 := Nat.le_trans s.space (by decide)
  have sum : (lo (stage r (k+t+1)) 1).toNat = (slot r k (t+1) d).buffer.used + len := by
    unfold lo
    rw [add.val,lo,lo,a.size,a.count,Low.sum32 bound,Low.cut32,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),size]
  have event := put.result.count
  rw [sum] at event
  have pub := event.push (k := k) (n := t+1) pause.frames
    ((congrArg Journal.lost (pause.same d)).trans s.live) (by rw [size]; exact s.space)
  rw [a.body pause add.below] at pub
  refine ⟨pause,put.quiet,pub,put.dest,?_,avail.store put.result,
    put.result.countHead.trans ((add.below.head d).trans a.head),?_,
    (a.frame.trans ⟨.plain intact,add.other 4 (by decide)⟩).trans put.frame,
    fun j hj => (put.regs j).trans ((add.other j (upper_regs j hj).2.1).trans (a.preserved j hj))⟩
  · exact (put.regs 3).trans ((add.other 3 (by decide)).trans a.count)
  · exact event.used.trans (congrArg (·+len) size)

theorem SendStart.complete (s : SendStart r k n root d len) (o : Ordinary r) :
    Published r k n (n+7*len+1) root d len :=
  (s.prefix o (Nat.le_refl len)).publish o s

theorem Published.exact (p : Published r k n t root d len) :
    sent r k (t+1) d = sent r k n d ++ block r (k+n) len ∧
    taken r k (t+1) d = taken r k n d := by
  rw [sent_next,taken_next,p.gain.write_eq,p.gain.read_eq,List.append_nil]
  unfold sent taken
  rw [p.prior.same]
  exact ⟨rfl,rfl⟩

end JobChannel.HTTPS.Agent.Pipes
