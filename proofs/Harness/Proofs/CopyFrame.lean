import Harness.Proofs.PipeCopyIterations

noncomputable section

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

theorem cellLow (d : Pipe) (hi : i < chunkMax) : (cell d i).toNat < 0x1600000 := by
  have bd := baseLow d
  have addr := cellVal d hi
  unfold chunkMax at hi
  omega

theorem scratchLow (hi : i < chunkMax) : (scratch i).toNat < 0x1600000 := by
  have bd := scratchVal hi
  unfold chunkMax at hi
  omega

theorem scratchCell (d : Pipe) (hi : i < chunkMax) (hl : l < chunkMax) :
    scratch i ≠ cell d l := by
  have bd := baseLow d
  have offset := scratchVal hi
  have addr := cellVal d hl
  unfold chunkMax at hl
  intro eq
  rw [eq] at offset
  omega

theorem cellDiff (d : Pipe) (hi : i < chunkMax) (hl : l < chunkMax) (ne : i ≠ l) :
    cell d i ≠ cell d l := by
  have a := cellVal d hi
  have b := cellVal d hl
  intro eq
  rw [eq] at a
  omega

theorem scratchDiff (hi : i < chunkMax) (hl : l < chunkMax) (ne : i ≠ l) :
    scratch i ≠ scratch l := by
  have a := scratchVal hi
  have b := scratchVal hl
  intro eq
  rw [eq] at a
  omega

def temp (r : KernelRun) (k i : Nat) := ramReadByte (r.state k).cpu.external (scratch i)

def block (r : KernelRun) (k n : Nat) : Bytes :=
  List.ofFn fun i : Fin n => temp r k i.val

theorem block_size : (block r k n).length = n := by simp [block]

theorem ByteCopy.keepsTemp (h : ByteCopy r k (cell d i) b) (hi : i < chunkMax)
    (hl : l < chunkMax) : temp r (k+7) l = temp r k l :=
  h.away (cellLow d hi) (scratchLow hl) (scratchCell d hl hi)

theorem ByteCopy.keepsCell (h : ByteCopy r k (scratch i) b) (hi : i < chunkMax)
    (d : Pipe) (hl : l < chunkMax) :
    (sampleAt r (k+7) d).buffer.atIndex l = (sampleAt r k d).buffer.atIndex l :=
  h.away (scratchLow hi) (cellLow d hl) (Ne.symm (scratchCell d hi hl))

theorem ByteCopy.otherCell (h : ByteCopy r k (cell d i) b) (hi : i < chunkMax)
    (hl : l < chunkMax) (ne : l ≠ i) :
    (sampleAt r (k+7) d).buffer.atIndex l = (sampleAt r k d).buffer.atIndex l :=
  h.away (cellLow d hi) (cellLow d hl) (cellDiff d hl hi ne)

theorem ByteCopy.otherTemp (h : ByteCopy r k (scratch i) b) (hi : i < chunkMax)
    (hl : l < chunkMax) (ne : l ≠ i) : temp r (k+7) l = temp r k l :=
  h.away (scratchLow hi) (scratchLow hl) (scratchDiff hl hi ne)

theorem ByteCopy.keepsHead (h : ByteCopy r k (scratch i) b) (hi : i < chunkMax) (d : Pipe) :
    (sampleAt r (k+7) d).buffer.head = (sampleAt r k d).buffer.head := by
  have link := headVal d
  have bytes := scratchVal hi
  have bd := baseLow d
  unfold chunkMax at hi
  exact (h.after.frame.head d).trans ((congrArg UInt32.toNat
    (h.write.wordApart (x := base d+12) (by omega) (by omega) (by omega))).trans
      (h.before.frame.head d))

theorem ByteCopy.keepsUsed (h : ByteCopy r k (scratch i) b) (hi : i < chunkMax) (d : Pipe) :
    (sampleAt r (k+7) d).buffer.used = (sampleAt r k d).buffer.used :=
  (h.after.frame.used d).trans (((h.write.scratchByte hi).2 d).used.trans (h.before.frame.used d))

theorem currentBounded (ok : Frames r k n) (live : (record r k n d).lost = none) :
    (current r k n d).Bounded :=
  ⟨Nat.mod_lt _ (by decide),((ok.valid d).1 live).2⟩

end JobChannel.HTTPS.Agent.Pipes
