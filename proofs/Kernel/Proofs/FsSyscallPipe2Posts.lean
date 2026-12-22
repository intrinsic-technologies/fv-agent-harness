import Kernel.Proofs.FsSyscallPipe2Channels
import Kernel.Proofs.FsSyscallPipe2Fds
import Kernel.Proofs.FsRunRecords

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe (openFile pipeHeader procAddr slotAddr)
open Kernel.Proofs.Direct.FsRun (writeEnd writeHeader TableBytes)
open Kernel.Proofs.KernelObjects.FdPipe.Linked (pipeField)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
local notation "lm" => Direct.FsRun.lm

variable {m m0 a : Ram} {i : Fin 16} {q j1 j2 f0 f1 : Nat}

def installed (a : Ram) (i : Fin 16) (f0 f1 : Nat) (A0 A1 : BitVec 16) (F0 F1 : BitVec 8) : Ram :=
  memStore (memStore (memStore (memStore a (slotAddr (procAddr i) (BitVec.ofNat 64 f0)) A0)
    (Fcntl.flagAddr i (BitVec.ofNat 64 f0)) F0) (slotAddr (procAddr i) (BitVec.ofNat 64 f1)) A1)
    (Fcntl.flagAddr i (BitVec.ofNat 64 f1)) F1

def Below (p : Addr) : Prop := p.toNat < 0x211d60

def Shared (p : Addr) : Prop := 0x211d60 ≤ p.toNat ∧ p.toNat < 0x222ae0

theorem shared_file (j : Fin 128) : Inside Shared (openFileAddr lm j.val) 12 := by
  have e := Direct.FsRun.file_nat j.isLt
  have hj := j.isLt
  unfold Inside Shared
  rw [e]
  exact ⟨by omega,by omega,fun _ l u => ⟨by omega,by omega⟩⟩

theorem shared_pipe (p : Fin 16) : Inside Shared (pipeAddr lm p.val) 20 := by
  have e := Direct.FsRun.pipe_nat p.isLt
  have hp := p.isLt
  unfold Inside Shared
  rw [e]
  exact ⟨by omega,by omega,fun _ l u => ⟨by omega,by omega⟩⟩

theorem below_fd (k : Fin 16) (d : Fin 32) : Inside Below (fdAddr lm k d) 2 := by
  have e := fd_nat' k d
  have hk := k.isLt
  have hd := d.isLt
  unfold Inside Below
  rw [e]
  exact ⟨by omega,by omega,fun _ _ u => by omega⟩

theorem table_fd (k : Fin 16) (d : Fin 32) : Inside TableBytes (fdAddr lm k d) 2 := by
  have e := fd_nat' k d
  have hk := k.isLt
  have hd := d.isLt
  unfold Inside
  rw [e]
  exact ⟨by omega,by omega,fun _ l u => .inr (.inl ⟨k,by unfold Window; omega⟩)⟩

theorem table_file (j : Fin 128) : Inside TableBytes (openFileAddr lm j.val) 4 := by
  have e := Direct.FsRun.file_nat j.isLt
  have hj := j.isLt
  unfold Inside
  rw [e]
  exact ⟨by omega,by omega,fun _ l u => .inr (.inr (.inl ⟨j,by unfold Window; omega⟩))⟩

theorem open_of_frame {P : Addr → Prop} {n : Ram} (f : Frame P m n)
    (area : ∀ j : Fin 128, Inside P (openFileAddr lm j.val) 12) (j : Fin 128) :
    openFile n j = openFile m j := by
  have ar := area j
  rw [Direct.FsRun.file_read,Direct.FsRun.file_read]
  congr 1
  · have word := ar.sub 0 4 (by decide)
    rw [show openFileAddr lm j.val + BitVec.ofNat 64 0 = openFileAddr lm j.val from BitVec.add_zero _] at word
    exact congrArg BitVec.toNat (f.load (n := 32) word)
  · exact congrArg BitVec.toNat (f.load (n := 32) (ar.sub 4 4 (by decide)))
  · exact congrArg BitVec.toNat (f.load (n := 32) (ar.sub 8 4 (by decide)))

theorem header_of_frame {P : Addr → Prop} {n : Ram} (f : Frame P m n)
    (area : ∀ p : Fin 16, Inside P (pipeAddr lm p.val) 20) (p : Fin 16) :
    pipeHeader n p = pipeHeader m p := by
  have ar := area p
  simp only [Kernel.Proofs.KernelObjects.FdPipe.Linked.pipeHeader_eq,Direct.FsRun.linked_pipe]
  rw [f.load (n := 32) (ar.sub 0 4 (by decide)),f.load (n := 32) (ar.sub 4 4 (by decide)),
    f.load (n := 32) (ar.sub 8 4 (by decide)),f.load (n := 32) (ar.sub 12 4 (by decide)),
    f.load (n := 32) (ar.sub 16 4 (by decide))]

theorem stack_shared (m : Ram) (s : Addr) {k : Nat} (v : BitVec k) (lo : 0x1000000 ≤ s.toNat)
    (hi : s.toNat + k/8 ≤ 2^64) : Frame Shared m (memStore m s v) :=
  Frame.afterWrite _ _ _ (.refl _) hi fun p hp l _ => by unfold Shared at hp; omega

theorem stack_below (m : Ram) (s : Addr) {k : Nat} (v : BitVec k) (lo : 0x1000000 ≤ s.toNat)
    (hi : s.toNat + k/8 ≤ 2^64) : Frame Below m (memStore m s v) :=
  Frame.afterWrite _ _ _ (.refl _) hi fun p hp l _ => by unfold Below at hp; omega

theorem ofNat64 {f : Nat} (hf : f < 32) : (BitVec.ofNat 64 f).toNat = f := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem installed_shared (A0 A1 : BitVec 16) (F0 F1 : BitVec 8) (hf0 : f0 < 32) (hf1 : f1 < 32) :
    Frame Shared a (installed a i f0 f1 A0 A1 F0 F1) := by
  have s0 := Fcntl.slot_nat i (fd_small hf0)
  have s1 := Fcntl.slot_nat i (fd_small hf1)
  have g0 := Fcntl.flag_nat i (fd_small hf0)
  have g1 := Fcntl.flag_nat i (fd_small hf1)
  rw [ofNat64 hf0] at s0
  rw [ofNat64 hf1] at s1
  have hi := i.isLt
  unfold installed
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _ (.refl _) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_
  all_goals first
    | (intro p hp l u; unfold Shared at hp; omega)
    | omega

theorem ne_cell {k : Fin 16} {d : Fin 32} {f : Nat} (e : ¬ (k = i ∧ d.val = f)) :
    k.val ≠ i.val ∨ d.val ≠ f := by
  by_cases ek : k = i
  · subst ek
    exact .inr fun h => e ⟨rfl,h⟩
  · exact .inl fun h => ek (Fin.ext h)

theorem installed_cell (A0 A1 : BitVec 16) (F0 F1 : BitVec 8) (hf0 : f0 < 32) (hf1 : f1 < 32)
    (fne : f0 ≠ f1) (k : Fin 16) (d : Fin 32) :
    memLoad (installed a i f0 f1 A0 A1 F0 F1) (fdAddr lm k d) 16 =
      if k = i ∧ d.val = f0 then A0 else if k = i ∧ d.val = f1 then A1
      else memLoad a (fdAddr lm k d) 16 := by
  have s0 := Fcntl.slot_nat i (fd_small hf0)
  have s1 := Fcntl.slot_nat i (fd_small hf1)
  have g0 := Fcntl.flag_nat i (fd_small hf0)
  have g1 := Fcntl.flag_nat i (fd_small hf1)
  rw [ofNat64 hf0] at s0
  rw [ofNat64 hf1] at s1
  have c := fd_nat' k d
  have hi := i.isLt
  have hk := k.isLt
  have hd := d.isLt
  unfold installed
  rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
  by_cases e0 : k = i ∧ d.val = f0
  · rw [ite_eq_left e0]
    have ki : k.val = i.val := congrArg Fin.val e0.1
    have df : d.val = f0 := e0.2
    rw [read_past _ _ _ _ _ (by unfold Separate; omega),read_past _ _ _ _ _ (by unfold Separate; omega)]
    have same : fdAddr lm k d = slotAddr (procAddr i) (BitVec.ofNat 64 f0) := by
      apply BitVec.eq_of_toNat_eq
      omega
    rw [same]
    exact read_back _ _ _ rfl (by decide)
  · rw [ite_eq_right e0]
    have n0 := ne_cell e0
    by_cases e1 : k = i ∧ d.val = f1
    · rw [ite_eq_left e1]
      have ki : k.val = i.val := congrArg Fin.val e1.1
      have df : d.val = f1 := e1.2
      have same : fdAddr lm k d = slotAddr (procAddr i) (BitVec.ofNat 64 f1) := by
        apply BitVec.eq_of_toNat_eq
        omega
      rw [same]
      exact read_back _ _ _ rfl (by decide)
    · rw [ite_eq_right e1]
      have n1 := ne_cell e1
      rw [read_past _ _ _ _ _ (by unfold Separate; omega),read_past _ _ _ _ _ (by unfold Separate; omega),
        read_past _ _ _ _ _ (by unfold Separate; omega)]

theorem alloc_below (hq : q < 16) (h1 : j1 < 128) (h2 : j2 < 128) :
    Frame Below m0 (allocRam m0 q j1 j2) := by
  have c1 := Direct.FsRun.file_nat h1
  have c2 := Direct.FsRun.file_nat h2
  have f0 : Frame Below m0 (hdrRam m0 q) :=
    (header_frame (m := m0) hq).mono fun _ hp w => by unfold Below at hp; unfold Window at w; omega
  have f1 : Frame Below (hdrRam m0 q) (writeEnd (hdrRam m0 q) (openFileAddr lm j1) q false) :=
    (row_frame h1 false).mono fun _ hp w => by unfold Below at hp; unfold Window at w; omega
  have f2 : Frame Below (midRam m0 q j1) (writeEnd (midRam m0 q j1) (openFileAddr lm j2) q true) :=
    (row_frame h2 true).mono fun _ hp w => by unfold Below at hp; unfold Window at w; omega
  unfold allocRam
  refine (((f0.trans f1).trans ?_).trans f2).trans (stack_below _ _ _ (by decide) (by decide))
  unfold midRam
  exact stack_below _ _ _ (by decide) (by decide)

theorem q32 (hq : q < 16) : (BitVec.ofNat 32 q).toNat = q := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem stack_open (m : Ram) (s : Addr) (v : BitVec 32) (lo : 0x1000000 ≤ s.toNat)
    (hi : s.toNat + 32/8 ≤ 2^64) (k : Fin 128) : openFile (memStore m s v) k = openFile m k :=
  open_of_frame (stack_shared m s v lo hi) shared_file k

theorem stack_header (m : Ram) (s : Addr) (v : BitVec 32) (lo : 0x1000000 ≤ s.toNat)
    (hi : s.toNat + 32/8 ≤ 2^64) (p : Fin 16) : pipeHeader (memStore m s v) p = pipeHeader m p :=
  header_of_frame (stack_shared m s v lo hi) shared_pipe p

theorem alloc_first (hq : q < 16) (h1 : j1 < 128) (h2 : j2 < 128) (ne : j2 ≠ j1) :
    openFile (allocRam m0 q j1 j2) ⟨j1,h1⟩ = ⟨1,3,q⟩ := by
  unfold allocRam
  rw [stack_open _ _ _ (by decide) (by decide),row_other h2 true ⟨j1,h1⟩ (Ne.symm ne)]
  unfold midRam
  rw [stack_open _ _ _ (by decide) (by decide),row_open h1 false,q32 hq]
  rfl

theorem alloc_second (hq : q < 16) (h2 : j2 < 128) :
    openFile (allocRam m0 q j1 j2) ⟨j2,h2⟩ = ⟨1,4,q⟩ := by
  unfold allocRam
  rw [stack_open _ _ _ (by decide) (by decide),row_open h2 true,q32 hq]
  rfl

theorem alloc_other (hq : q < 16) (h1 : j1 < 128) (h2 : j2 < 128) (k : Fin 128)
    (n1 : k.val ≠ j1) (n2 : k.val ≠ j2) :
    openFile (allocRam m0 q j1 j2) k = openFile m0 k := by
  unfold allocRam
  rw [stack_open _ _ _ (by decide) (by decide),row_other h2 true k n2]
  unfold midRam
  rw [stack_open _ _ _ (by decide) (by decide),row_other h1 false k n1]
  exact header_other_row hq k

theorem alloc_header (hq : q < 16) (h1 : j1 < 128) (h2 : j2 < 128) :
    (pipeHeader (allocRam m0 q j1 j2) ⟨q,hq⟩).used = 1 ∧
    (pipeHeader (allocRam m0 q j1 j2) ⟨q,hq⟩).readers = 1 ∧
    (pipeHeader (allocRam m0 q j1 j2) ⟨q,hq⟩).writers = 1 := by
  have eq : pipeHeader (allocRam m0 q j1 j2) ⟨q,hq⟩ = pipeHeader (hdrRam m0 q) ⟨q,hq⟩ := by
    unfold allocRam
    rw [stack_header _ _ _ (by decide) (by decide),row_pipe h2 true]
    unfold midRam
    rw [stack_header _ _ _ (by decide) (by decide),row_pipe h1 false]
  obtain ⟨u,r,w,_,_⟩ := Direct.FsRun.header_written m0 hq
  rw [eq,Kernel.Proofs.KernelObjects.FdPipe.Linked.pipeHeader_eq]
  have a0 : pipeField q 0 = pipeAddr lm q := by
    rw [Direct.FsRun.linked_pipe]
    exact BitVec.add_zero _
  have a4 : pipeField q 4 = pipeAddr lm q + 4 := Direct.FsRun.linked_pipe q 4
  have a8 : pipeField q 8 = pipeAddr lm q + 8 := Direct.FsRun.linked_pipe q 8
  refine ⟨?_,?_,?_⟩
  · show (memLoad (hdrRam m0 q) (pipeField q 0) 32).toNat = 1
    rw [a0]
    exact congrArg BitVec.toNat u
  · show (memLoad (hdrRam m0 q) (pipeField q 4) 32).toNat = 1
    rw [a4]
    exact congrArg BitVec.toNat r
  · show (memLoad (hdrRam m0 q) (pipeField q 8) 32).toNat = 1
    rw [a8]
    exact congrArg BitVec.toNat w

theorem alloc_headers (hq : q < 16) (h1 : j1 < 128) (h2 : j2 < 128) (p : Fin 16) (ne : p.val ≠ q) :
    pipeHeader (allocRam m0 q j1 j2) p = pipeHeader m0 p := by
  unfold allocRam
  rw [stack_header _ _ _ (by decide) (by decide),row_pipe h2 true]
  unfold midRam
  rw [stack_header _ _ _ (by decide) (by decide),row_pipe h1 false]
  exact header_other_pipe hq p ne

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
