import Kernel.Proofs.FsSyscallPipe2Created
import Kernel.Proofs.KernelTables.RuntimeFdPutTables

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe (FdTables openFile pipeHeader slotNumber ExcludesAt ValidObject
  PreservesTables)
open Kernel.Proofs.KernelObjects.FdPipe.Linked (fileField pipeField slotField fileField_toNat
  pipeField_toNat slotField_toNat openFile_eq pipeHeader_eq slotNumber_eq)
open Kernel.Proofs.Direct.FsRun (writeEnd writeEnd_frame writeHeader writeHeader_frame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
local notation "lm" => Direct.FsRun.lm

variable {m : Ram} {q j : Nat}

theorem field_row (k : Fin 128) (off : Nat) (hoff : off ≤ 8) :
    (fileField k.val off).toNat = 0x211d60 + 24 * k.val + off := by
  have := k.isLt
  exact fileField_toNat (by omega)

theorem row_addr (hj : j < 128) (off : Nat) (hoff : off ≤ 16) :
    fileField j off = openFileAddr lm j + BitVec.ofNat 64 off := by
  apply BitVec.eq_of_toNat_eq
  rw [fileField_toNat (by omega),addr_sum _ _ (by have := row_inside hj; omega),row_inside hj]
  all_goals omega

theorem row_tag (hj : j < 128) (wr : Bool) :
    memLoad (writeEnd m (openFileAddr lm j) q wr) (openFileAddr lm j) 64 =
      if wr then 0x400000001#64 else 0x300000001#64 := by
  have a := row_inside hj
  have e8 : (openFileAddr lm j + 8).toNat = (openFileAddr lm j).toNat + 8 := addr_sum _ 8 (by omega)
  have e12 : (openFileAddr lm j + 12).toNat = (openFileAddr lm j).toNat + 12 :=
    addr_sum _ 12 (by omega)
  have e16 : (openFileAddr lm j + 16).toNat = (openFileAddr lm j).toNat + 16 :=
    addr_sum _ 16 (by omega)
  unfold writeEnd
  simp (disch := first | decide | (unfold Separate; omega)) only [read_past,read_back]

theorem row_obj (hj : j < 128) (wr : Bool) :
    memLoad (writeEnd m (openFileAddr lm j) q wr) (openFileAddr lm j + 8) 32 = BitVec.ofNat 32 q := by
  have a := row_inside hj
  have e8 : (openFileAddr lm j + 8).toNat = (openFileAddr lm j).toNat + 8 := addr_sum _ 8 (by omega)
  have e12 : (openFileAddr lm j + 12).toNat = (openFileAddr lm j).toNat + 12 :=
    addr_sum _ 12 (by omega)
  have e16 : (openFileAddr lm j + 16).toNat = (openFileAddr lm j).toNat + 16 :=
    addr_sum _ 16 (by omega)
  unfold writeEnd
  simp (disch := first | decide | (unfold Separate; omega)) only [read_past,read_back]

theorem row_open (hj : j < 128) (wr : Bool) :
    openFile (writeEnd m (openFileAddr lm j) q wr) ⟨j,hj⟩ =
      ⟨1,if wr then 4 else 3,(BitVec.ofNat 32 q).toNat⟩ := by
  have tag := row_tag (m := m) (q := q) hj wr
  have lo := extractLsb'_memLoad (writeEnd m (openFileAddr lm j) q wr) (openFileAddr lm j)
    (n := 64) 0 32 (by decide) (by decide) (by decide)
  have hi := extractLsb'_memLoad (writeEnd m (openFileAddr lm j) q wr) (openFileAddr lm j)
    (n := 64) 32 32 (by decide) (by decide) (by decide)
  rw [tag] at lo hi
  change _ = memLoad _ (openFileAddr lm j + 0#64) 32 at lo
  change _ = memLoad _ (openFileAddr lm j + 4#64) 32 at hi
  rw [BitVec.add_zero] at lo
  rw [openFile_eq,row_addr hj 0 (by decide),row_addr hj 4 (by decide),row_addr hj 8 (by decide)]
  simp only [BitVec.add_zero]
  have obj := row_obj (m := m) (q := q) hj wr
  simp only [show (BitVec.ofNat 64 8 : Addr) = 8 from rfl] at obj ⊢
  rw [← lo,← hi,obj]
  all_goals (cases wr <;> rfl)

theorem row_frame (hj : j < 128) (wr : Bool) :
    Frame (fun p => ¬ Window (0x211d60 + 24*j) 24 p) m (writeEnd m (openFileAddr lm j) q wr) := by
  have a := row_inside hj
  have fr := writeEnd_frame m q wr (a := openFileAddr lm j) (by omega)
  rw [a] at fr
  exact fr

theorem row_other (hj : j < 128) (wr : Bool) (k : Fin 128) (ne : k.val ≠ j) :
    openFile (writeEnd m (openFileAddr lm j) q wr) k = openFile m k := by
  have fr := row_frame (m := m) (q := q) hj wr
  have hk := k.isLt
  have ld (off : Nat) (hoff : off ≤ 8) :
      memLoad (writeEnd m (openFileAddr lm j) q wr) (fileField k.val off) 32 =
        memLoad m (fileField k.val off) 32 := by
    have e := field_row k off hoff
    exact fr.load ⟨by omega,by omega,fun p lo hi w => by unfold Window at w; omega⟩
  rw [openFile_eq,openFile_eq,ld 0 (by decide),ld 4 (by decide),ld 8 (by decide)]

theorem row_pipe (hj : j < 128) (wr : Bool) (p : Fin 16) :
    pipeHeader (writeEnd m (openFileAddr lm j) q wr) p = pipeHeader m p := by
  have fr := row_frame (m := m) (q := q) hj wr
  have hp := p.isLt
  have ld (off : Nat) (hoff : off ≤ 16) :
      memLoad (writeEnd m (openFileAddr lm j) q wr) (pipeField p.val off) 32 =
        memLoad m (pipeField p.val off) 32 := by
    have e : (pipeField p.val off).toNat = 0x212960 + 0x1018 * p.val + off :=
      pipeField_toNat (by omega)
    exact fr.load ⟨by omega,by omega,fun a lo hi w => by unfold Window at w; omega⟩
  rw [pipeHeader_eq,pipeHeader_eq,ld 0 (by decide),ld 4 (by decide),ld 8 (by decide),
    ld 12 (by decide),ld 16 (by decide)]

theorem row_slot (hj : j < 128) (wr : Bool) (p : Fin 16) (fd : Fin 32) :
    slotNumber (writeEnd m (openFileAddr lm j) q wr) p fd = slotNumber m p fd := by
  have fr := row_frame (m := m) (q := q) hj wr
  have hp := p.isLt
  have hf := fd.isLt
  have e : (slotField p.val fd.val).toNat = 0x20d210 + 0x390 * p.val + 0x308 + 4 * fd.val :=
    slotField_toNat (by omega)
  rw [slotNumber_eq,slotNumber_eq]
  rw [fr.load (n := 16) ⟨by omega,by omega,fun a lo hi w => by unfold Window at w; omega⟩]

theorem rowInit_tables (hj : j < 128) (hq : q < 16) (wr : Bool) (h : FdTables m) :
    FdTables (writeEnd m (openFileAddr lm j) q wr) := by
  refine ⟨fun r hr k hk => ?_,fun p fd => ?_,fun k hk => ?_,fun p hp => ?_,fun n hn k hk1 => ?_⟩
  · unfold writeEnd
    iterate 4 apply memStore_isSome
    exact h.present r hr k hk
  · rw [row_slot hj wr]
    exact h.slots p fd
  · by_cases e : k.val = j
    · have ek : k = ⟨j,hj⟩ := Fin.ext e
      subst ek
      rw [row_open hj wr]
      refine .inr ⟨by cases wr <;> simp,?_⟩
      simp
      omega
    · rw [row_other hj wr k e] at hk ⊢
      exact h.objects k hk
  · rw [row_pipe hj wr] at hp ⊢
    exact h.pipes p hp
  · by_cases e : k.val = j
    · have ek : k = ⟨j,hj⟩ := Fin.ext e
      subst ek
      rw [row_open hj wr] at hk1
      cases wr <;> simp at hk1
    · rw [row_other hj wr k e] at hk1 ⊢
      exact h.fileExclusion n hn k hk1

theorem pipe_addr' (hq : q < 16) (off : Nat) (hoff : off ≤ 16) :
    pipeField q off = pipeAddr lm q + BitVec.ofNat 64 off := by
  have a := Direct.FsRun.pipe_nat hq
  apply BitVec.eq_of_toNat_eq
  rw [pipeField_toNat (by omega),addr_sum _ _ (by omega),a]
  all_goals omega

theorem header_frame (hq : q < 16) :
    Frame (fun p => ¬ Window (0x212960 + 0x1018*q) 20 p) m (writeHeader m (pipeAddr lm q)) := by
  have a := Direct.FsRun.pipe_nat hq
  have fr := writeHeader_frame m (a := pipeAddr lm q) (by omega)
  rw [a] at fr
  exact fr

theorem header_empty (hq : q < 16) :
    memLoad (writeHeader m (pipeAddr lm q)) (pipeField q 12) 32 = 0 ∧
    memLoad (writeHeader m (pipeAddr lm q)) (pipeField q 16) 32 = 0 := by
  have a := Direct.FsRun.pipe_nat hq
  have z : memLoad (writeHeader m (pipeAddr lm q)) (pipeAddr lm q + 12) 64 = 0#64 := by
    unfold writeHeader
    exact read_back _ _ 0#64 rfl (by decide)
  have lo := extractLsb'_memLoad (writeHeader m (pipeAddr lm q)) (pipeAddr lm q + 12)
    (n := 64) 0 32 (by decide) (by decide) (by decide)
  have hi := extractLsb'_memLoad (writeHeader m (pipeAddr lm q)) (pipeAddr lm q + 12)
    (n := 64) 32 32 (by decide) (by decide) (by decide)
  rw [z] at lo hi
  have e12 : pipeField q 12 = pipeAddr lm q + 12 + BitVec.ofNat 64 (0/8) := by
    rw [pipe_addr' hq 12 (by decide),BitVec.add_assoc]; rfl
  have e16 : pipeField q 16 = pipeAddr lm q + 12 + BitVec.ofNat 64 (32/8) := by
    rw [pipe_addr' hq 16 (by decide),BitVec.add_assoc]; rfl
  rw [e12,e16,← lo,← hi]
  exact ⟨rfl,rfl⟩

theorem header_other_row (hq : q < 16) (k : Fin 128) :
    openFile (writeHeader m (pipeAddr lm q)) k = openFile m k := by
  have fr := header_frame (m := m) hq
  have hk := k.isLt
  have ld (off : Nat) (hoff : off ≤ 8) :
      memLoad (writeHeader m (pipeAddr lm q)) (fileField k.val off) 32 =
        memLoad m (fileField k.val off) 32 := by
    have e := field_row k off hoff
    exact fr.load ⟨by omega,by omega,fun p lo hi w => by unfold Window at w; omega⟩
  rw [openFile_eq,openFile_eq,ld 0 (by decide),ld 4 (by decide),ld 8 (by decide)]

theorem header_other_pipe (hq : q < 16) (p : Fin 16) (ne : p.val ≠ q) :
    pipeHeader (writeHeader m (pipeAddr lm q)) p = pipeHeader m p := by
  have fr := header_frame (m := m) hq
  have hp := p.isLt
  have ld (off : Nat) (hoff : off ≤ 16) :
      memLoad (writeHeader m (pipeAddr lm q)) (pipeField p.val off) 32 =
        memLoad m (pipeField p.val off) 32 := by
    have e : (pipeField p.val off).toNat = 0x212960 + 0x1018 * p.val + off :=
      pipeField_toNat (by omega)
    exact fr.load ⟨by omega,by omega,fun a lo hi w => by unfold Window at w; omega⟩
  rw [pipeHeader_eq,pipeHeader_eq,ld 0 (by decide),ld 4 (by decide),ld 8 (by decide),
    ld 12 (by decide),ld 16 (by decide)]

theorem header_slot (hq : q < 16) (p : Fin 16) (fd : Fin 32) :
    slotNumber (writeHeader m (pipeAddr lm q)) p fd = slotNumber m p fd := by
  have fr := header_frame (m := m) hq
  have hp := p.isLt
  have hf := fd.isLt
  have e : (slotField p.val fd.val).toNat = 0x20d210 + 0x390 * p.val + 0x308 + 4 * fd.val :=
    slotField_toNat (by omega)
  rw [slotNumber_eq,slotNumber_eq]
  rw [fr.load (n := 16) ⟨by omega,by omega,fun a lo hi w => by unfold Window at w; omega⟩]

theorem header_tables (hq : q < 16) (h : FdTables m) : FdTables (writeHeader m (pipeAddr lm q)) := by
  refine ⟨fun r hr k hk => ?_,fun p fd => ?_,fun k hk => ?_,fun p hp => ?_,fun n hn k hk1 => ?_⟩
  · unfold writeHeader
    iterate 3 apply memStore_isSome
    exact h.present r hr k hk
  · rw [header_slot hq]
    exact h.slots p fd
  · rw [header_other_row hq] at hk ⊢
    exact h.objects k hk
  · by_cases e : p.val = q
    · have ep : p = ⟨q,hq⟩ := Fin.ext e
      subst ep
      obtain ⟨hd,ct⟩ := header_empty (m := m) hq
      rw [pipeHeader_eq]
      refine ⟨?_,?_,BitVec.isLt _,BitVec.isLt _⟩
      · simp only [hd]; decide
      · simp only [ct]; decide
    · rw [header_other_pipe hq p e] at hp ⊢
      exact h.pipes p hp
  · rw [header_other_row hq] at hk1 ⊢
    exact h.fileExclusion n hn k hk1

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
