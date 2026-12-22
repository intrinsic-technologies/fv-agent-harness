import Kernel.Proofs.FsRunInstall

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Rows (p j : Nat) (m : Ram) : Prop where
  pipes : ∀ q, q < 16 →
    if q < p then BootPipe m q else memLoad m (pipeAddr lm q) 32 = 0
  files : ∀ k, k < 128 →
    if k < j then BootFile m k else memLoad m (openFileAddr lm k) 32 = 0

variable {p j q k : Nat} {m r : Ram} {a : Addr} {P : Addr → Prop}

theorem BootPipes.rows (h : BootPipes p m) : Rows p (2*p) m := by
  constructor
  · intro q small
    split
    · exact h.pipes _ (by assumption)
    · exact h.unused _ (by omega) small
  · intro k small
    split
    · exact h.files _ (by assumption)
    · exact h.free _ (by omega) small

theorem Rows.boot (h : Rows p (2*p) m) (small : p ≤ 4) : BootPipes p m := by
  refine ⟨small,?_,?_,?_,?_⟩
  · intro q lt
    exact (ite_eq_left lt).mp (h.pipes q (by omega))
  · intro k lt
    exact (ite_eq_left lt).mp (h.files k (by omega))
  · intro q ge hi
    exact (ite_eq_right (Nat.not_lt.mpr ge)).mp (h.pipes q hi)
  · intro k ge hi
    exact (ite_eq_right (Nat.not_lt.mpr ge)).mp (h.files k hi)

theorem Rows.refs (h : Rows p j m) (small : k < 128) :
    memLoad m (openFileAddr lm k) 32 = if k < j then 1 else 0 := by
  have entry := h.files k small
  by_cases used : k < j
  · rw [ite_eq_left used] at entry ⊢
    exact entry.1
  · rw [ite_eq_right used] at entry ⊢
    exact entry

private theorem row_read (frame : Frame P m r)
    (lo : 0x211d60 ≤ a.toNat) (hi : a.toNat+24 ≤ 0x222ae0)
    (here : ∀ b, Window a.toNat 24 b → P b)
    (off width : Nat) (ok : off + width/8 ≤ 24) :
    memLoad r (a + BitVec.ofNat 64 off) width =
    memLoad m (a + BitVec.ofNat 64 off) width := by
  apply frame.load
  exact Inside.plus (by omega) (by omega) (fun b h₁ h₂ => here b ⟨by omega,by omega⟩)

private theorem keepPipe (h : Rows p j m) (small : q < 16) (frame : Frame P m r)
    (here : ∀ b, Window (pipeAddr lm q).toNat 24 b → P b) :
    if q < p then BootPipe r q else memLoad r (pipeAddr lm q) 32 = 0 := by
  have := pipe_nat small
  have eq := row_read (a := pipeAddr lm q) frame (by omega) (by omega) here
  have base := eq 0 32 (by decide)
  rw [BitVec.add_zero] at base
  unfold BootPipe
  dsimp only
  simp only [BitVec.ofNat_eq_ofNat]
  rw [base,eq 4 32 (by decide),eq 8 32 (by decide),eq 12 32 (by decide),eq 16 32 (by decide)]
  exact h.pipes q small

private theorem keepFile (h : Rows p j m) (small : k < 128) (frame : Frame P m r)
    (here : ∀ b, Window (openFileAddr lm k).toNat 24 b → P b) :
    if k < j then BootFile r k else memLoad r (openFileAddr lm k) 32 = 0 := by
  have := file_nat small
  have eq := row_read (a := openFileAddr lm k) frame (by omega) (by omega) here
  have base := eq 0 32 (by decide)
  rw [BitVec.add_zero] at base
  unfold BootFile
  dsimp only
  simp only [BitVec.ofNat_eq_ofNat]
  rw [base,eq 4 32 (by decide),eq 8 32 (by decide),eq 12 32 (by decide),eq 16 64 (by decide)]
  exact h.files k small

theorem Rows.frame (h : Rows p j m) (fr : Frame PipeArea m r) : Rows p j r := by
  constructor
  · intro q small
    apply keepPipe h small fr
    have := pipe_nat small
    intro b inside
    unfold Window at inside
    unfold PipeArea
    omega
  · intro k small
    apply keepFile h small fr
    have := file_nat small
    intro b inside
    unfold Window at inside
    unfold PipeArea
    omega

theorem Rows.header (h : Rows p j m) (small : p < 16) :
    Rows (p+1) j (writeHeader m (pipeAddr lm p)) := by
  have := pipe_nat small
  have fr := writeHeader_frame m (a := pipeAddr lm p) (by omega)
  constructor
  · intro q hi
    by_cases same : q = p
    · subst q
      rw [ite_eq_left (Nat.lt_succ_self p)]
      exact header_written m small
    simp only [show q < p+1 ↔ q < p by omega]
    apply keepPipe h hi fr
    have := pipe_nat hi
    intro b inside overlap
    unfold Window at inside overlap
    omega
  · intro k hi
    apply keepFile h hi fr
    have := file_nat hi
    intro b inside overlap
    unfold Window at inside overlap
    omega

theorem Rows.endpoint (h : Rows p j m) (small : j < 128)
    (pipe : Nat) (writer : Bool) (idx : j = 2*pipe + writer.toNat) :
    Rows p (j+1) (writeEnd m (openFileAddr lm j) pipe writer) := by
  have := file_nat small
  have fr := writeEnd_frame m pipe writer (a := openFileAddr lm j) (by omega)
  constructor
  · intro q hi
    apply keepPipe h hi fr
    have := pipe_nat hi
    intro b inside overlap
    unfold Window at inside overlap
    omega
  · intro k hi
    by_cases same : k = j
    · subst k
      rw [ite_eq_left (Nat.lt_succ_self j)]
      exact end_written m small idx
    simp only [show k < j+1 ↔ k < j by omega]
    apply keepFile h hi fr
    have := file_nat hi
    intro b inside overlap
    unfold Window at inside overlap
    omega

theorem BootPipes.install (h : BootPipes p m) (small : p < 4) :
    let m := writeHeader m (pipeAddr lm p)
    let m := writeEnd m (openFileAddr lm (2*p)) p false
    let m := memStore m 0x123ff98 (BitVec.ofNat 32 (2*p))
    let m := writeEnd m (openFileAddr lm (2*p+1)) p true
    let m := memStore m 0x123ff9c (BitVec.ofNat 32 (2*p+1))
    BootPipes (p+1) m := by
  have reader := (h.rows.header (by omega)).endpoint (by omega) p false rfl
  have save (u : Ram) (a : Addr) (v : BitVec 32) (lo : 0x123ff98 ≤ a.toNat)
      (hi : a.toNat ≤ 0x123ff9c) : Frame PipeArea u (memStore u a v) := by
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro b inside l _
    unfold PipeArea at inside
    omega
  have saved := reader.frame (save _ 0x123ff98 (BitVec.ofNat 32 (2*p)) (by decide) (by decide))
  have writer := saved.endpoint (by omega) p true rfl
  rw [show 2*p+1+1 = 2*(p+1) by omega] at writer
  exact (writer.boot (by omega)).frame
    (save _ 0x123ff9c (BitVec.ofNat 32 (2*p+1)) (by decide) (by decide))

end Kernel.Proofs.Direct.FsRun
