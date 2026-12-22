import Kernel.Proofs.ProcRecoveryLoadRow

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def indexMem (s : Addr) (j : Nat) (m : Ram) :=
  memStore m (s-80) (bump j)

def offsetMem (s : Addr) (j : Nat) (m : Ram) :=
  memStore (indexMem s j m) (s-88) (phOff m (phAt j))

def fileMem (s : Addr) (j : Nat) (m : Ram) :=
  memStore (offsetMem s j m) (s-96) (phFilesz m (phAt j))

def segmentMem (s : Addr) (j : Nat) (m : Ram) :=
  memStore (memStore (fileMem s j m) (s-104) (phVa m (phAt j))) (s-112) (phMemsz m (phAt j))

def spills (s : Addr) := Window (s.toNat-112) 40

structure Fields (s : Addr) (j : Nat) (m t : Ram) : Prop where
  index : memLoad t (s-80) 64 = bump j
  off : memLoad t (s-88) 64 = phOff m (phAt j)
  file : memLoad t (s-96) 64 = phFilesz m (phAt j)
  va : memLoad t (s-104) 64 = phVa m (phAt j)
  len : memLoad t (s-112) 64 = phMemsz m (phAt j)

variable {i : Fin 16} {s src info : Addr} {x : View} {j : Nat} {m t u : Ram}

theorem Caller.spill (h : Caller i s src info x) (k : Nat) (l : 80 ≤ k) (r : k ≤ 112) :
    Inside (spills s) (s-bump k) 8 := by
  have := h.below k (by omega)
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  exact ⟨by omega,by omega,fun _ a b => ⟨by omega,by omega⟩⟩

theorem Fields.frame (h : Caller i s src info x) (f : Fields s j m t)
    (keep : Frame (spills s) t u) : Fields s j m u :=
  ⟨(keep.load (n := 64) (h.spill 80 (by decide) (by decide))).trans f.index,
   (keep.load (n := 64) (h.spill 88 (by decide) (by decide))).trans f.off,
   (keep.load (n := 64) (h.spill 96 (by decide) (by decide))).trans f.file,
   (keep.load (n := 64) (h.spill 104 (by decide) (by decide))).trans f.va,
   (keep.load (n := 64) (h.spill 112 (by decide) (by decide))).trans f.len⟩

theorem storeSpill {a : Addr} (v : Addr) (loc : Inside (spills s) a 8)
    (fr : Frame (fun p => ¬ spills s p) m t) :
    Frame (fun p => ¬ spills s p) m (memStore t a v) :=
  Frame.afterWrite _ _ _ fr (by have := loc.1; omega)
    fun p hp lo hi => hp (loc.2.2 p lo hi)

theorem spillFrames (h : Caller i s src info x) (j : Nat) (m : Ram) :
    Frame scratch m (indexMem s j m) ∧
    Frame scratch m (offsetMem s j m) ∧
    Frame scratch m (fileMem s j m) ∧
    Frame (fun p => ¬ spills s p) m (segmentMem s j m) := by
  have free : ∀ p, scratch p → ¬ spills s p := by
    have := h.low
    intro p a b
    unfold scratch Window at a
    unfold spills Window at b
    omega
  have first := storeSpill (bump j) (h.spill 80 (by decide) (by decide)) (Frame.refl m)
  have second := storeSpill (phOff m (phAt j)) (h.spill 88 (by decide) (by decide)) first
  have third := storeSpill (phFilesz m (phAt j)) (h.spill 96 (by decide) (by decide)) second
  have fourth := storeSpill (phVa m (phAt j)) (h.spill 104 (by decide) (by decide)) third
  exact ⟨first.mono free,second.mono free,third.mono free,
    storeSpill (phMemsz m (phAt j)) (h.spill 112 (by decide) (by decide)) fourth⟩

theorem segmentFields (h : Caller i s src info x) (j : Nat) (m : Ram) :
    Fields s j m (segmentMem s j m) := by
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  have a : (s-80).toNat = s.toNat-80 := h.below 80 (by decide)
  have b : (s-88).toNat = s.toNat-88 := h.below 88 (by decide)
  have c : (s-96).toNat = s.toNat-96 := h.below 96 (by decide)
  have d : (s-104).toNat = s.toNat-104 := h.below 104 (by decide)
  have e : (s-112).toNat = s.toNat-112 := h.below 112 (by decide)
  constructor <;> simp (disch := (unfold Separate; omega)) only
    [segmentMem,fileMem,offsetMem,indexMem,read_past,word64_at]

theorem segmentReads (h : Caller i s src info x) (m : Ram) (hi : j < 16) :
    memLoad (indexMem s j m) (phAt j+8#64) 64 = phOff m (phAt j) ∧
    memLoad (offsetMem s j m) (phAt j+16#64) 64 = phVa m (phAt j) ∧
    memLoad (offsetMem s j m) (phAt j+32#64) 64 = phFilesz m (phAt j) ∧
    memLoad (fileMem s j m) (phAt j+40#64) 64 = phMemsz m (phAt j) := by
  obtain ⟨a,b,c,_⟩ := spillFrames h j m
  have r := row_frame b j hi
  exact ⟨(row_frame a j hi).2.1,r.2.2.1,r.2.2.2.1,(row_frame c j hi).2.2.2.2⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
