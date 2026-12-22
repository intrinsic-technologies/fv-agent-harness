import Harness.Proofs.PipeReadHeadUpdate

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

structure Consumed (r : KernelRun) (k n t : Nat) (root : Word) (d : Pipe) (len : Nat) : Prop where
  prior : Waits r k n t
  quiet : Low.NoIssue r (k+t)
  loss : Change r k t d [] ((current r k n d).peek len)
  dest : Reached r (k+(t+1)) root 0x202664
  count : reg (stage r (k+(t+1))) 3 = num len
  area : Area (r.state (k+(t+1))).cpu.external d
  head : (slot r k (t+1) d).buffer.head = (current r k n d).index len
  used : (slot r k (t+1) d).buffer.used = (slot r k n d).buffer.used - len

theorem AdvancedHead.reduce (a : AdvancedHead r k n t root d len)
    (s : ReadCopied r k n root d len) (o : Ordinary r) :
    Consumed r k n t root d len := by
  have last := storeReduced o a.dest a.area a.addr
  have room : len ≤ (slot r k t d).buffer.used :=
    Nat.le_trans s.ready (Nat.le_of_eq a.used.symm)
  have update := last.result.count
  rw [sub_count a.area a.count (Nat.le_trans s.ready s.bound) room] at update
  have event := update.pop (k := k) (n := t) a.wait.frames (a.wait.live s.live) room
  rw [a.wait.peek a.cells] at event
  exact ⟨a.wait,last.quiet,event,last.dest,(last.regs 3).trans a.count,a.area.store last.result,
    last.result.countHead.trans a.head,update.used.trans (congrArg (· - len) a.used)⟩

theorem ReadCopied.complete (s : ReadCopied r k n root d len) (o : Ordinary r) :
    Consumed r k n (n+4) root d len :=
  (s.head o).reduce s o

theorem ReadCopied.intact (s : ReadCopied r k n root d len) (o : Ordinary r) :
    Intact r (k+n) (k+(n+5)) := by
  have a := s.head o
  exact a.frame.trans (storeReduced o a.dest a.area a.addr).frame

theorem Consumed.exact (p : Consumed r k n t root d len) :
    sent r k (t+1) d = sent r k n d ∧
    taken r k (t+1) d = taken r k n d ++ (current r k n d).peek len := by
  rw [sent_next,taken_next,p.loss.write_eq,p.loss.read_eq,List.append_nil]
  unfold sent taken
  rw [p.prior.same]
  exact ⟨rfl,rfl⟩

theorem Consumed.synced (h : Consumed r k n t root d len) :
    InSync r k (t+1) d := by
  unfold InSync
  rw [h.head]
  change ((taken r k n d).length % chunkMax + len) % chunkMax =
    (taken r k (t+1) d).length % chunkMax
  rw [h.exact.2,List.length_append,Nat.mod_add_mod]
  simp only [Ring.peek,List.length_ofFn]

theorem Consumed.next (h : Consumed r k n t root d len) : Window r k (t+1) d :=
  ⟨h.loss.frames,h.loss.active,h.synced,h.area⟩

theorem Published.next (h : Published r k n t root d len) (sync : InSync r k n d) :
    Window r k (t+1) d := ⟨h.gain.frames,h.gain.active,h.synced sync,h.area⟩

theorem WriteReady.complete (s : WriteReady r k n root d len) (o : Ordinary r) :
    Published r k n (n+6+7*len+1) root d len := by
  obtain ⟨range,ptr,kept,start⟩ := s.load o
  have gap := Waits.plain (l := n+6) s.frames range
  have result := start.complete o
  have payload := range.frame.block (len := len)
    (Nat.le_trans (Nat.le_add_left _ _) s.space)
  have used : (slot r k (n+6) d).buffer.used = (slot r k n d).buffer.used := range.frame.used d
  exact ⟨gap.trans result.prior,result.quiet,payload ▸ result.gain,result.dest,result.count,result.area,
    result.head.trans (range.frame.head d),result.used.trans (congrArg (·+len) used),
    (Intact.mk (.plain range) ptr).trans result.frame,kept.trans result.preserved⟩

end JobChannel.HTTPS.Agent.Pipes
