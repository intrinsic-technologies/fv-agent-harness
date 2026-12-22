import Harness.Proofs.PipePhysicalStores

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

open Low.Loop (Side pc cursor)

structure ByteCopy (r : KernelRun) (k : Nat) (x : Word) (b : UInt8) : Prop where
  before : Low.Still r k (k+3)
  write : After r (k+3) x b.toBitVec
  quiet : Low.NoIssue r (k+3)
  after : Low.Still r (k+4) (k+7)
  frame : Shelter r k (k+7)

theorem ByteCopy.area (h : ByteCopy r k x b) (a : Area (r.state k).cpu.external d) :
    Area (r.state (k+7)).cpu.external d :=
  ((a.move h.before.frame).store h.write).move h.after.frame

theorem ByteCopy.atDest (h : ByteCopy r k x b) (lt : x.toNat < 0x1600000) :
    ramReadByte (r.state (k+7)).cpu.external x = b := by
  rw [h.after.frame.byte lt,h.write.byte lt]

theorem ByteCopy.away (h : ByteCopy r k x b) (lt : x.toNat < 0x1600000)
    (bound : p.toNat < 0x1600000) (ne : p ≠ x) :
    ramReadByte (r.state (k+7)).cpu.external p = ramReadByte (r.state k).cpu.external p := by
  have diff : p.toNat ≠ x.toNat := fun e => ne (BitVec.eq_of_toNat_eq e)
  rw [h.after.frame.byte bound,h.write.away bound (by omega) (by omega),h.before.frame.byte bound]

theorem ByteCopy.head (h : ByteCopy r k (cell d i) b) (hi : i < chunkMax) :
    (sampleAt r (k+7) d).buffer.head = (sampleAt r k d).buffer.head := by
  have link := headVal d
  have bytes := cellVal d hi
  have bd := baseLow d
  unfold chunkMax at hi
  exact (h.after.frame.head d).trans ((congrArg UInt32.toNat
    (h.write.wordApart (x := base d+12) (by omega) (by omega) (by omega))).trans
      (h.before.frame.head d))

theorem ByteCopy.used (h : ByteCopy r k (cell d i) b) (hi : i < chunkMax) :
    (sampleAt r (k+7) d).buffer.used = (sampleAt r k d).buffer.used :=
  (h.after.frame.used d).trans ((h.write.put hi).used.trans (h.before.frame.used d))

theorem ByteCopy.free (h : ByteCopy r (k+n) (cell d i) b) (ok : Frames r k n) (off : Nat)
    (pos : i = (current r k n d).index off)
    (room : (slot r k n d).buffer.used ≤ off) (fits : off < chunkMax) :
    Waits r k n (n+7) := by
  have a := Waits.plain (l := n+3) ok h.before
  have addr : i < chunkMax := pos.symm ▸ (current r k n d).in_range off
  have touch := h.write.put addr
  have idx : i = (current r k (n+3) d).index off := pos.trans (a.index_eq d off).symm
  have space : (slot r k (n+3) d).buffer.used ≤ off :=
    Nat.le_trans (Nat.le_of_eq (h.before.frame.used d)) room
  have mid := a.add (touch.free (k := k) (n := n+3) a.frames idx space fits) h.quiet
  exact mid.trans (Waits.plain mid.frames h.after)

theorem ByteCopy.privateStep (h : ByteCopy r (k+n) (scratch i) b) (ok : Frames r k n)
    (hi : i < chunkMax) : Waits r k n (n+7) := by
  have a := Waits.plain (l := n+3) ok h.before
  have mid := a.add (.of_all a.frames (h.write.scratchByte hi).2) h.quiet
  exact mid.trans (Waits.plain mid.frames h.after)

structure WriteIteration (r : KernelRun) (k : Nat) (root : Word) (d : Pipe)
    (i n idx : Nat) : Prop where
  copy : ByteCopy r k (cell d idx) (ramReadByte (r.state k).cpu.external (scratch i))
  dest : Reached r (k+7) root (pc .send (i+1) n)
  val : reg (stage r (k+7)) 6 = num (i+1)
  other : ∀ j, j ≠ 6 → j ≠ 7 → j ≠ 8 → reg (stage r (k+7)) j = reg (stage r k) j

structure ReadIteration (r : KernelRun) (k : Nat) (root : Word) (d : Pipe)
    (i n idx : Nat) : Prop where
  copy : ByteCopy r k (scratch i) ((sampleAt r k d).buffer.atIndex idx)
  dest : Reached r (k+7) root (pc .recv (i+1) n)
  val : reg (stage r (k+7)) 1 = num (i+1)
  other : ∀ j, j ≠ 1 → j ≠ 2 → reg (stage r (k+7)) j = reg (stage r k) j

end JobChannel.HTTPS.Agent.Pipes
