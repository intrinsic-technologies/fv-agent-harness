import Kernel.Proofs.FsSyscallPipe2Balance
import Kernel.Proofs.FsRunEnds

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe (openFile pipeHeader OpenFile PipeHeader)
open Kernel.Proofs.KernelObjects.FdPipe.Linked (pipeField pipeField_toNat fileField fileField_toNat
  openFile_eq pipeHeader_eq)
open Kernel.Proofs.Direct.FsRun (Ends contributes writeEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
local notation "lm" => Direct.FsRun.lm

structure InstalledEnds (m r : Ram) (q : Fin 16) (j1 j2 : Fin 128) : Prop where
  row1 : (openFile r j1).refs ≠ 0 ∧ (openFile r j1).kind = 3 ∧ (openFile r j1).obj = q.val
  row2 : (openFile r j2).refs ≠ 0 ∧ (openFile r j2).kind = 4 ∧ (openFile r j2).obj = q.val
  rows : ∀ k, k ≠ j1 → k ≠ j2 → openFile r k = openFile m k
  hdr : (pipeHeader r q).used = 1 ∧ (pipeHeader r q).readers = 1 ∧ (pipeHeader r q).writers = 1
  hdrs : ∀ p, p ≠ q → pipeHeader r p = pipeHeader m p

variable {m r : Ram} {q : Fin 16} {j1 j2 : Fin 128}

def readerOnly (m : Ram) (q : Fin 16) (j1 : Fin 128) : Ram :=
  memStore (memStore (writeEnd m (openFileAddr lm j1.val) q.val false) (pipeField q.val 0) 1#32)
    (pipeField q.val 4) 1#32

theorem reader_row (k : Fin 128) :
    openFile (readerOnly m q j1) k = openFile (writeEnd m (openFileAddr lm j1.val) q.val false) k := by
  have hk := k.isLt
  have hq := q.isLt
  have ld (off : Nat) (hoff : off ≤ 8) :
      memLoad (readerOnly m q j1) (fileField k.val off) 32 =
        memLoad (writeEnd m (openFileAddr lm j1.val) q.val false) (fileField k.val off) 32 := by
    have e := field_row k off hoff
    have a : (pipeField q.val 0).toNat = 0x212960 + 0x1018 * q.val + 0 := pipeField_toNat (by omega)
    have b : (pipeField q.val 4).toNat = 0x212960 + 0x1018 * q.val + 4 := pipeField_toNat (by omega)
    unfold readerOnly
    rw [read_past _ _ _ _ _ (by unfold Separate; omega),read_past _ _ _ _ _ (by unfold Separate; omega)]
  rw [openFile_eq,openFile_eq,ld 0 (by decide),ld 4 (by decide),ld 8 (by decide)]

theorem reader_pipe (p : Fin 16) :
    pipeHeader (readerOnly m q j1) p =
      if p = q then ⟨1,1,(pipeHeader m q).writers,(pipeHeader m q).head,(pipeHeader m q).count⟩
      else pipeHeader m p := by
  have hp := p.isLt
  have hq := q.isLt
  have base : pipeHeader (writeEnd m (openFileAddr lm j1.val) q.val false) p = pipeHeader m p :=
    row_pipe j1.isLt false p
  have a : (pipeField q.val 0).toNat = 0x212960 + 0x1018 * q.val + 0 := pipeField_toNat (by omega)
  have b : (pipeField q.val 4).toNat = 0x212960 + 0x1018 * q.val + 4 := pipeField_toNat (by omega)
  have ld (off : Nat) (hoff : off ≤ 16)
      (apart : 0x212960 + 0x1018 * p.val + off + 4 ≤ 0x212960 + 0x1018 * q.val ∨
        0x212960 + 0x1018 * q.val + 8 ≤ 0x212960 + 0x1018 * p.val + off) :
      memLoad (readerOnly m q j1) (pipeField p.val off) 32 =
        memLoad (writeEnd m (openFileAddr lm j1.val) q.val false) (pipeField p.val off) 32 := by
    have e : (pipeField p.val off).toNat = 0x212960 + 0x1018 * p.val + off := pipeField_toNat (by omega)
    unfold readerOnly
    rw [read_past _ _ _ _ _ (by unfold Separate; omega),read_past _ _ _ _ _ (by unfold Separate; omega)]
  by_cases e : p = q
  · subst e
    rw [ite_eq_left rfl]
    have u : memLoad (readerOnly m p j1) (pipeField p.val 0) 32 = 1#32 := by
      unfold readerOnly
      rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
      exact read_back _ _ _ rfl (by decide)
    have rd : memLoad (readerOnly m p j1) (pipeField p.val 4) 32 = 1#32 := by
      unfold readerOnly
      exact read_back _ _ _ rfl (by decide)
    rw [← base,pipeHeader_eq,pipeHeader_eq,u,rd,ld 8 (by decide) (by omega),ld 12 (by decide) (by omega),
      ld 16 (by decide) (by omega)]
    rfl
  · rw [ite_eq_right e,← base]
    have ne : p.val ≠ q.val := fun h => e (Fin.ext h)
    rw [pipeHeader_eq,pipeHeader_eq,ld 0 (by decide) (by omega),ld 4 (by decide) (by omega),
      ld 8 (by decide) (by omega),ld 12 (by decide) (by omega),ld 16 (by decide) (by omega)]

theorem reader_open (k : Fin 128) :
    openFile (readerOnly m q j1) k = if k = j1 then ⟨1,3,q.val⟩ else openFile m k := by
  rw [reader_row]
  by_cases e : k = j1
  · subst e
    rw [ite_eq_left rfl]
    have := row_open (m := m) (q := q.val) k.isLt false
    rw [this]
    have hq := q.isLt
    simp
    omega
  · rw [ite_eq_right e]
    exact row_other j1.isLt false k fun h => e (Fin.ext h)

theorem contributes_row {a b : Ram} {k : Fin 128} (h : openFile a k = openFile b k) (p : Fin 16)
    (kind : Nat) : contributes a p kind k = contributes b p kind k := by
  unfold contributes
  rw [h]

theorem ends_installed (en : Ends m) (h : InstalledEnds m r q j1 j2)
    (zero1 : (openFile m j1).refs = 0) (zero2 : (openFile m j2).refs = 0)
    (unused : (pipeHeader m q).used = 0) (ne : j1 ≠ j2) : Ends r := by
  have tot : (pipeHeader m q).readers = 0 ∧ (pipeHeader m q).writers = 0 := by
    have u := en.used q
    rw [unused] at u
    have r3 := en.readers q
    have w4 := en.writers q
    by_cases z : Direct.FsRun.total m q 3 + Direct.FsRun.total m q 4 = 0
    · omega
    · rw [ite_eq_right z] at u
      exact absurd u (by decide)
  have c0 (a : Ram) (k : Fin 128) (zero : (openFile a k).refs = 0) (p : Fin 16) (kind : Nat) :
      contributes a p kind k = 0 := by
    unfold contributes
    rw [ite_eq_right]
    intro c
    exact c.1 zero
  have e1 : Ends (readerOnly m q j1) := by
    refine en.replace j1 (fun p kind k hk => (contributes_row ?_ p kind).symm) (fun p => ?_)
      (fun p => ?_) (fun p => ?_)
    · rw [reader_open,ite_eq_right hk]
    · rw [c0 m j1 zero1,reader_pipe]
      unfold contributes
      rw [reader_open,ite_eq_left rfl]
      by_cases e : p = q
      · subst e; simp [tot.1]
      · have : q.val ≠ p.val := fun h => e (Fin.ext h).symm
        rw [ite_eq_right e]; simp [this]
    · rw [c0 m j1 zero1,reader_pipe]
      unfold contributes
      rw [reader_open,ite_eq_left rfl]
      by_cases e : p = q
      · subst e; simp
      · rw [ite_eq_right e]; simp
    · rw [reader_pipe]
      by_cases e : p = q
      · subst e; simp [tot.2]
      · rw [ite_eq_right e]; exact en.active p
  have r1j2 : (openFile (readerOnly m q j1) j2).refs = 0 := by
    rw [reader_open,ite_eq_right (Ne.symm ne)]; exact zero2
  refine e1.replace j2 (fun p kind k hk => ?_) (fun p => ?_) (fun p => ?_) (fun p => ?_)
  · by_cases e : k = j1
    · subst e
      unfold contributes
      rw [reader_open,ite_eq_left rfl]
      obtain ⟨a,b,c⟩ := h.row1
      simp [a,b,c]
    · exact contributes_row (by rw [reader_open,ite_eq_right e,h.rows k e hk]) p kind
  · rw [c0 _ j2 r1j2,reader_pipe]
    have c3 : contributes r p 3 j2 = 0 := by
      unfold contributes
      rw [ite_eq_right]
      intro c
      have := h.row2.2.1
      omega
    rw [c3]
    by_cases e : p = q
    · subst e; simp [h.hdr.2.1]
    · rw [ite_eq_right e,h.hdrs p e]
  · rw [c0 _ j2 r1j2,reader_pipe]
    unfold contributes
    obtain ⟨a,b,c⟩ := h.row2
    by_cases e : p = q
    · subst e; simp [a,b,c,h.hdr.2.2,tot.2]
    · have : q.val ≠ p.val := fun h => e (Fin.ext h).symm
      rw [ite_eq_right e,h.hdrs p e]; simp [b,c,this]
  · by_cases e : p = q
    · subst e; simp [h.hdr.1,h.hdr.2.1,h.hdr.2.2]
    · rw [h.hdrs p e]; exact en.active p

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
