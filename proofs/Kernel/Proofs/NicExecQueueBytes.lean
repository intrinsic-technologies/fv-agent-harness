import Kernel.Proofs.NicExecQueueSetup
import Kernel.Proofs.FlowCertQueueWire
import Kernel.Proofs.FlowCertQueuePayload

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open FlowCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Outside (p : Addr) := ¬ Window 0x123ff60 64 p ∧ ¬ Window 0x123fe88 8 p

def cqRam (m : Ram) (words : BitVec 8) (base : Addr) : Ram :=
  memStore (memStore (memStore (memStore (memStore (txCqZeroRam m)
    0x123ff62 3#8)
    0x123ff65 words)
    0x123ff66 0x100#16)
    0x123ff68 0xffffffff#32)
    0x123ff6c base

def sqRam (m : Ram) (dir : BitVec 8) (id : BitVec 16) (base : Addr) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore (txSqZeroRam m)
    0x123ff60 0#16)
    0x123ff62 1#8)
    0x123ff64 dir)
    0x123ff66 0x101#16)
    0x123ff68 id)
    0x123ff6a 0x100#16)
    0x123ff6c base

theorem cqZero (m : Ram) : Bytes (txCqZeroRam m) 0x123ff60 64 (fun _ => 0) := by
  intro i hi
  unfold txCqZeroRam
  simp (disch := decide) only [zeroWordAt,BitVec.reduceToNat]
  rw [addr_nat (by omega)]
  repeat' split
  all_goals first | rfl | omega

theorem sqZero (m : Ram) (i : Nat) (lo : 3 ≤ i) (hi : i < 64) :
    peek (txSqZeroRam m) (BitVec.ofNat 64 (0x123ff60+i)) = some 0 := by
  unfold txSqZeroRam
  simp (disch := decide) only [zeroWordAt,BitVec.reduceToNat]
  rw [addr_nat (by omega)]
  repeat' split
  all_goals first | rfl | omega

theorem cqBytes (m : Ram) (words : BitVec 8) (base : Addr) :
    Bytes (cqRam m words base) 0x123ff60 64
      (fun i => (tabulateBytes 64 (cqByte words base))[i]!) := by
  intro i hi
  simp only [tabulateGet _ hi]
  unfold cqRam cqByte
  have fit : 0x123ff60+i < 2^64 := by omega
  iterate 5
    rw [peekRelative _ _ _ 0x123ff60 i (by decide) (by decide) fit]
    simp only [BitVec.reduceToNat,Nat.reduceSub,Nat.reduceDiv,Nat.reduceAdd]
    split
    · rfl
  exact cqZero m i hi

theorem sqBytes (m : Ram) (dir : BitVec 8) (id : BitVec 16) (base : Addr) :
    Bytes (sqRam m dir id base) 0x123ff60 64
      (fun i => (tabulateBytes 64 (sqByte dir id base))[i]!) := by
  intro i hi
  simp only [tabulateGet _ hi]
  unfold sqRam sqByte
  have fit : 0x123ff60+i < 2^64 := by omega
  iterate 6
    rw [peekRelative _ _ _ 0x123ff60 i (by decide) (by decide) fit]
    simp only [BitVec.reduceToNat,Nat.reduceSub,Nat.reduceDiv,Nat.reduceAdd]
    split
    · rfl
  rw [peekRelative _ _ _ 0x123ff60 i (by decide) (by decide) fit]
  simp only [BitVec.reduceToNat,Nat.reduceSub,Nat.reduceDiv,Nat.reduceAdd]
  split
  · simp [storedByte]
  exact sqZero m i (by omega) hi

theorem cqFrame (m : Ram) (words : BitVec 8) (base : Addr) :
    Frame Outside m (cqRam m words base) := by
  intro p hp
  unfold Outside Window at hp
  unfold cqRam txCqZeroRam
  iterate 13
    rw [peekValue _ _ _ _ (by decide), ite_eq_right (by
      simp only [BitVec.reduceToNat]
      omega)]

theorem sqFrame (m : Ram) (dir : BitVec 8) (id : BitVec 16) (base : Addr) :
    Frame Outside m (sqRam m dir id base) := by
  intro p hp
  unfold Outside Window at hp
  unfold sqRam txSqZeroRam
  iterate 15
    rw [peekValue _ _ _ _ (by decide), ite_eq_right (by
      simp only [BitVec.reduceToNat]
      omega)]

end Kernel.Proofs.Direct.NicExec.Queue
