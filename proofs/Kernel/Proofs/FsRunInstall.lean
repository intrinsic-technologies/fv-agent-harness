import Kernel.Proofs.FsRunBootPipes
import Kernel.Proofs.Readback
import X86Proofs.Refine.Lemma.Store

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def writeHeader (m : Ram) (a : Addr) : Ram :=
  let m := memStore m a 1#32
  let m := memStore m (a+4) 0x100000001#64
  memStore m (a+12) 0#64

def writeEnd (m : Ram) (a : Addr) (p : Nat) (writer : Bool) : Ram :=
  let m := memStore m a (if writer then 0x400000001#64 else 0x300000001#64)
  let m := memStore m (a+8) (BitVec.ofNat 32 p)
  let m := memStore m (a+12) (if writer then 1#32 else 0#32)
  memStore m (a+16) 0#64

variable {m r : Ram} {a v : Addr} {p j : Nat} {writer : Bool}

private theorem split64 (h : memLoad m a 64 = v) :
    memLoad m a 32 = v.extractLsb' 0 32 ∧
    memLoad m (a+4) 32 = v.extractLsb' 32 32 := by
  have lo := extractLsb'_memLoad m a (n := 64) 0 32 (by decide) (by decide) (by decide)
  have hi := extractLsb'_memLoad m a (n := 64) 32 32 (by decide) (by decide) (by decide)
  rw [h] at lo hi
  change _ = memLoad m (a+0#64) 32 at lo
  rw [BitVec.add_zero] at lo
  exact ⟨lo.symm,hi.symm⟩

private theorem add4 (a : Addr) : (a+4)+4 = a+8 ∧ (a+12)+4 = a+16 := by
  constructor <;> rw [BitVec.add_assoc] <;> rfl

private theorem offsets (h : a.toNat + 24 ≤ 2^30) :
    (a+4).toNat = a.toNat+4 ∧ (a+8).toNat = a.toNat+8 ∧
    (a+12).toNat = a.toNat+12 ∧ (a+16).toNat = a.toNat+16 :=
  ⟨addr_sum a 4 (by omega),addr_sum a 8 (by omega),addr_sum a 12 (by omega),
    addr_sum a 16 (by omega)⟩

theorem writeHeader_frame (m : Ram) (h : a.toNat + 24 ≤ 2^30) :
    Frame (fun q => ¬ Window a.toNat 20 q) m (writeHeader m a) := by
  obtain ⟨e4,_,e12,_⟩ := offsets h
  unfold writeHeader
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _
    (Frame.refl _) (by omega) ?_) (by omega) ?_) (by omega) ?_ <;>
    intro q outside lo hi <;> exact outside ⟨by omega,by omega⟩

theorem writeEnd_frame (m : Ram) (p : Nat) (writer : Bool) (h : a.toNat + 24 ≤ 2^30) :
    Frame (fun q => ¬ Window a.toNat 24 q) m (writeEnd m a p writer) := by
  obtain ⟨_,e8,e12,e16⟩ := offsets h
  unfold writeEnd
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_)
    (by omega) ?_) (by omega) ?_) (by omega) ?_ <;>
    intro q outside lo hi <;> exact outside ⟨by omega,by omega⟩

theorem header_written (m : Ram) (small : p < 16) :
    BootPipe (writeHeader m (pipeAddr lm p)) p := by
  let a := pipeAddr lm p
  have h : a.toNat + 24 ≤ 2^30 := by unfold a; rw [pipe_nat small]; omega
  obtain ⟨e4,_,e12,_⟩ := offsets h
  have first : memLoad (writeHeader m a) a 32 = 1#32 := by
    unfold writeHeader
    simp (disch := first | decide | (unfold Separate; omega)) only [read_past,read_back]
  have counters : memLoad (writeHeader m a) (a+4) 64 = 0x100000001#64 := by
    unfold writeHeader
    simp (disch := first | decide | (unfold Separate; omega)) only [read_past,read_back]
  have empty : memLoad (writeHeader m a) (a+12) 64 = 0 :=
    by unfold writeHeader; exact read_back _ _ 0#64 rfl (by decide)
  obtain ⟨b,c⟩ := split64 counters
  obtain ⟨d,e⟩ := split64 empty
  rw [(add4 a).1] at c
  rw [(add4 a).2] at e
  exact ⟨first,b,c,d,e⟩

theorem end_written (m : Ram) (small : j < 128) (eq : j = 2*p + writer.toNat) :
    BootFile (writeEnd m (openFileAddr lm j) p writer) j := by
  let a := openFileAddr lm j
  have h : a.toNat + 24 ≤ 2^30 := by unfold a; rw [file_nat small]; omega
  obtain ⟨_,e8,e12,e16⟩ := offsets h
  have tag : memLoad (writeEnd m a p writer) a 64 =
      if writer then 0x400000001#64 else 0x300000001#64 := by
    unfold writeEnd
    simp (disch := first | decide | (unfold Separate; omega)) only [read_past,read_back]
  have obj : memLoad (writeEnd m a p writer) (a+8) 32 = BitVec.ofNat 32 p := by
    unfold writeEnd
    simp (disch := first | decide | (unfold Separate; omega)) only [read_past,read_back]
  have flags : memLoad (writeEnd m a p writer) (a+12) 32 =
      if writer then 1#32 else 0#32 := by
    unfold writeEnd
    simp (disch := first | decide | (unfold Separate; omega)) only [read_past,read_back]
  have offset : memLoad (writeEnd m a p writer) (a+16) 64 = 0 :=
    by unfold writeEnd; exact read_back _ _ 0#64 rfl (by decide)
  obtain ⟨b,c⟩ := split64 tag
  unfold BootFile
  dsimp only
  cases writer <;> simp only [Bool.toNat_false,Bool.toNat_true] at eq
  · rw [show j % 2 = 0 by omega,show j / 2 = p by omega]
    exact ⟨b,c,obj,flags,offset⟩
  · rw [show j % 2 = 1 by omega,show j / 2 = p by omega]
    exact ⟨b,c,obj,flags,offset⟩

end Kernel.Proofs.Direct.FsRun
