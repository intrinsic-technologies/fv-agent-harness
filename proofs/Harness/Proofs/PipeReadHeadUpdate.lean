import Harness.Proofs.PipeLoopSetup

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

structure ReadCopied (r : KernelRun) (k n : Nat) (root : Word) (d : Pipe) (len : Nat) : Prop
    extends Window r k n d where
  ready : len ≤ (slot r k n d).buffer.used
  dest : Reached r (k+n) root 0x20264f
  count : reg (stage r (k+n)) 3 = num len
  addr : reg (stage r (k+n)) 12 = base d + 16

structure AdvancedHead (r : KernelRun) (k n t : Nat) (root : Word) (d : Pipe) (len : Nat) : Prop where
  wait : Waits r k n t
  area : Area (r.state (k+t)).cpu.external d
  dest : Reached r (k+t) root 0x202660
  count : reg (stage r (k+t)) 3 = num len
  addr : reg (stage r (k+t)) 12 = base d + 16
  head : (slot r k t d).buffer.head = (current r k n d).index len
  used : (slot r k t d).buffer.used = (slot r k n d).buffer.used
  frame : Intact r (k+n) (k+t)
  cells : ∀ i < chunkMax, (slot r k t d).buffer.atIndex i =
    (slot r k n d).buffer.atIndex i

theorem ReadCopied.head (s : ReadCopied r k n root d len) (o : Ordinary r) :
    AdvancedHead r k n (n+4) root d len := by
  have get := Low.readHeadAgain o s.dest (by rw [s.addr,Low.prevHead]) s.area.stage.head.toBacked
  have add := Low.addHead o get.dest
  have wrap := Low.wrapHead o add.dest
  have stable := get.still.trans (add.still.trans wrap.still)
  have avail := s.area.move stable.frame
  have keep (j : BitVec 5) (ne : j ≠ 0) :
      reg (stage r (k+n+3)) j = reg (stage r (k+n)) j := by
    rw [wrap.other j ne,add.other j ne,get.other j ne]
  have put := storeHead o wrap.dest avail ((keep _ (by decide)).trans s.addr)
  have prev := Waits.plain (l := n+3) s.frames stable
  obtain ⟨head,still⟩ := put.result.cursor
  have pending := prev.add (.of_all prev.frames still) put.quiet
  have bound : (slot r k n d).buffer.head + len ≤ 16384 := by
    have a := s.sync.bounded
    have b := Nat.le_trans s.ready s.bound
    unfold chunkMax at a b
    omega
  have val : reg (stage r (k+n+3)) 0 = num ((current r k n d).index len) := by
    rw [wrap.val,lo,add.val,lo,lo,get.val,get.other 3 (by decide),s.count,loadHeadValue s.area]
    have sum := Low.sum32 (i := (slot r k n d).buffer.head) (j := len) bound
    erw [sum,Low.mask]
    rw [s.sync]
    rfl
  refine ⟨pending,avail.store put.result,put.dest,
    (put.regs 3).trans ((keep _ (by decide)).trans s.count),
    (put.regs 12).trans ((keep _ (by decide)).trans s.addr),?_,
    (still d).used.trans (stable.frame.used d),
    (Intact.mk (.plain stable) (keep 4 (by decide))).trans put.frame,
    fun i hi => ((still d).cells i hi).trans (stable.frame.cell d hi)⟩
  refine head.trans ?_
  have fit := (current r k n d).in_range len
  unfold chunkMax at fit
  erw [lo,val,Low.cut32,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem sub_count (a : Area (r.state k).cpu.external d)
    (size : reg (stage r k) 3 = num len) (cap : len ≤ chunkMax)
    (fits : len ≤ (sampleAt r k d).buffer.used) :
    (memLoad (stage r k).external (base d + 16) 32 - lo (stage r k) 3).toNat =
      (sampleAt r k d).buffer.used - len := by
  have src : (memLoad (stage r k).external (base d + 16) 32).toNat =
      (sampleAt r k d).buffer.used := Low.wordAt a.stage.count.toBacked
  have dst : (lo (stage r k) 3).toNat = len := by
    unfold chunkMax at cap
    rw [lo,size,Low.cut32,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le,src,dst]
  rw [BitVec.le_def,src,dst]
  exact fits

end JobChannel.HTTPS.Agent.Pipes
