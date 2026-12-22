import Kernel.Proofs.FsSyscallPipe2Create
import Kernel.Proofs.FsRunInstall

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll ReleaseP)
open Kernel.Proofs.KernelObjects.FdPipe (ofileAddr)
open Kernel.Proofs.KernelObjects.FdPipe.PipeCreate (freeCount firstPipe)
open Kernel.Proofs.Direct.FsRun (writeHeader writeEnd writeHeader_frame writeEnd_frame)
open Kernel.Proofs.Direct.FsRun.Create (refs used delta)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
local notation "lm" => Direct.FsRun.lm

variable {m : Ram} {q j k : Nat} {U : Fin 4 → Prop}

theorem row_eq (i : Nat) : openFileAddr lm i = ofileAddr i := rfl

theorem firstPipe_some : ∀ {n i : Nat}, firstPipe m i n = some q →
    i ≤ q ∧ q < i+n ∧ used m q = 0 ∧ ∀ k, i ≤ k → k < q → used m k ≠ 0
  | 0, _, h => by simp [firstPipe] at h
  | n+1, i, h => by
    rw [firstPipe] at h
    by_cases z : memLoad m (Kernel.Proofs.KernelObjects.FdPipe.PipeCreate.pipeAddr i) 32 = 0
    · rw [ite_eq_left z] at h
      cases h
      exact ⟨Nat.le_refl _,by omega,z,fun k lo hi => absurd hi (by omega)⟩
    · rw [ite_eq_right z] at h
      obtain ⟨lo,hi,free,busy⟩ := firstPipe_some h
      refine ⟨by omega,by omega,free,fun k a b => ?_⟩
      by_cases e : k = i
      · subst e; exact z
      · exact busy k (by omega) b

theorem firstPipe_none : ∀ {n i : Nat}, firstPipe m i n = none →
    ∀ k, i ≤ k → k < i+n → used m k ≠ 0
  | 0, _, _, k, lo, hi => absurd hi (by omega)
  | n+1, i, h, k, lo, hi => by
    rw [firstPipe] at h
    by_cases z : memLoad m (Kernel.Proofs.KernelObjects.FdPipe.PipeCreate.pipeAddr i) 32 = 0
    · rw [ite_eq_left z] at h
      cases h
    · rw [ite_eq_right z] at h
      by_cases e : k = i
      · subst e; exact z
      · exact firstPipe_none h k (by omega) (by omega)

theorem row_inside (hi : k < 128) : (openFileAddr lm k).toNat = 0x211d60 + 24*k :=
  Direct.FsRun.file_nat hi

theorem refs_header (hq : q < 16) (hk : k < 128) :
    refs (writeHeader m (pipeAddr lm q)) k = refs m k := by
  have a := Direct.FsRun.pipe_nat hq
  have b := row_inside hk
  refine (writeHeader_frame m (by omega)).load ⟨by omega,by omega,fun p lo hi w => ?_⟩
  unfold Window at w
  omega

theorem refs_end {p : Nat} {wr : Bool} (hj : j < 128) (hk : k < 128) (ne : k ≠ j) :
    refs (writeEnd m (openFileAddr lm j) p wr) k = refs m k := by
  have a := row_inside hj
  have b := row_inside hk
  refine (writeEnd_frame m p wr (by omega)).load ⟨by omega,by omega,fun p lo hi w => ?_⟩
  unfold Window at w
  have : k < j ∨ j < k := by omega
  omega

theorem refs_taken {p : Nat} {wr : Bool} (hj : j < 128) :
    refs (writeEnd m (openFileAddr lm j) p wr) j ≠ 0 := by
  have a := row_inside hj
  have e8 : (openFileAddr lm j + 8).toNat = (openFileAddr lm j).toNat + 8 := addr_sum _ 8 (by omega)
  have e12 : (openFileAddr lm j + 12).toNat = (openFileAddr lm j).toNat + 12 :=
    addr_sum _ 12 (by omega)
  have e16 : (openFileAddr lm j + 16).toNat = (openFileAddr lm j).toNat + 16 :=
    addr_sum _ 16 (by omega)
  have tag : memLoad (writeEnd m (openFileAddr lm j) p wr) (openFileAddr lm j) 64 =
      if wr then 0x400000001#64 else 0x300000001#64 := by
    unfold writeEnd
    simp (disch := first | decide | (unfold Separate; omega)) only [read_past,read_back]
  have lo := extractLsb'_memLoad (writeEnd m (openFileAddr lm j) p wr) (openFileAddr lm j)
    (n := 64) 0 32 (by decide) (by decide) (by decide)
  rw [tag] at lo
  change _ = memLoad _ (openFileAddr lm j + 0#64) 32 at lo
  rw [BitVec.add_zero] at lo
  unfold refs
  rw [← lo]
  cases wr <;> decide

theorem refs_stack {a : Addr} {n : Nat} {v : BitVec n} (hk : k < 128)
    (lo : 0x222ae0 ≤ a.toNat) (fit : a.toNat + n/8 ≤ 2^64) :
    refs (memStore m a v) k = refs m k := by
  have b := row_inside hk
  unfold refs
  apply read_past
  unfold Separate
  omega

def hdrRam (m : Ram) (q : Nat) : Ram := writeHeader m (pipeAddr lm q)

def midRam (m : Ram) (q j1 : Nat) : Ram :=
  memStore (writeEnd (hdrRam m q) (openFileAddr lm j1) q false) 0x123fee0 (BitVec.ofNat 32 j1)

def allocRam (m : Ram) (q j1 j2 : Nat) : Ram :=
  memStore (writeEnd (midRam m q j1) (openFileAddr lm j2) q true) 0x123fee4 (BitVec.ofNat 32 j2)

structure Rows2 (m : Ram) (j1 j2 : Nat) : Prop where
  lt1 : j1 < 128
  lt2 : j2 < 128
  ne : j2 ≠ j1
  free1 : refs m j1 = 0
  free2 : refs m j2 = 0
  busy1 : ∀ i < j1, refs m i ≠ 0
  busy2 : ∀ i < j2, i ≠ j1 → refs m i ≠ 0

theorem refs_ofile (m : Ram) (i : Nat) : refs m i = memLoad m (ofileAddr i) 32 := by
  unfold refs
  rw [row_eq]

theorem count_hdr (hq : q < 16) : freeCount (hdrRam m q) 128 = freeCount m 128 :=
  count_eq (m' := hdrRam m q) (m := m) (n := 128) fun i hi =>
    (refs_ofile (hdrRam m q) i).symm.trans ((refs_header hq hi).trans (refs_ofile m i))

theorem refs_mid {j1 i : Nat} (hj : j1 < 128) (hi : i < 128) (ne : i ≠ j1) :
    refs (midRam m q j1) i = refs (hdrRam m q) i :=
  (refs_stack (m := writeEnd (hdrRam m q) (openFileAddr lm j1) q false) (a := 0x123fee0)
    (n := 32) (v := BitVec.ofNat 32 j1) hi (by decide) (by decide)).trans (refs_end hj hi ne)

theorem refs_mid_taken {j1 : Nat} (hj : j1 < 128) : refs (midRam m q j1) j1 ≠ 0 := by
  have e := refs_stack (m := writeEnd (hdrRam m q) (openFileAddr lm j1) q false) (a := 0x123fee0)
    (n := 32) (v := BitVec.ofNat 32 j1) hj (by decide) (by decide)
  intro h
  exact refs_taken (m := hdrRam m q) (p := q) (wr := false) hj (e.symm.trans h)

theorem first_row (hq : q < 16) (two : 2 ≤ freeCount m 128) :
    ∃ j1, j1 < 128 ∧ refs (hdrRam m q) j1 = 0 ∧ ∀ i < j1, refs (hdrRam m q) i ≠ 0 := by
  have eq2 := count_hdr (m := m) hq
  obtain ⟨j1,hj1,z1m,b1m⟩ := first_free (m := hdrRam m q) (n := 128) (by omega)
  exact ⟨j1,hj1,(refs_ofile _ _).trans z1m,fun i hi h => b1m i hi ((refs_ofile _ _).symm.trans h)⟩

theorem second_row {j1 : Nat} (hq : q < 16) (two : 2 ≤ freeCount m 128) (hj1 : j1 < 128)
    (z1 : refs (hdrRam m q) j1 = 0) :
    ∃ j2, j2 < 128 ∧ refs (midRam m q j1) j2 = 0 ∧ ∀ i < j2, refs (midRam m q j1) i ≠ 0 := by
  have eq2 := count_hdr (m := m) hq
  obtain ⟨j2,hj2,z2m,b2m⟩ := second_free (m := hdrRam m q) (m' := midRam m q j1) (j := j1)
    (N := 128)
    (fun i hi ne => (refs_ofile _ i).symm.trans ((refs_mid hj1 hi ne).trans (refs_ofile _ i)))
    ((refs_ofile _ _).symm.trans z1) (fun h => refs_mid_taken hj1 ((refs_ofile _ _).trans h))
    hj1 (by omega)
  exact ⟨j2,hj2,(refs_ofile _ _).trans z2m,fun i hi h => b2m i hi ((refs_ofile _ _).symm.trans h)⟩

theorem rows2 (hq : q < 16) (two : 2 ≤ freeCount m 128) :
    ∃ j1 j2, Rows2 m j1 j2 ∧ refs (hdrRam m q) j1 = 0 ∧ (∀ i < j1, refs (hdrRam m q) i ≠ 0) ∧
      refs (midRam m q j1) j2 = 0 ∧ (∀ i < j2, refs (midRam m q j1) i ≠ 0) := by
  obtain ⟨j1,hj1,z1,b1⟩ := first_row hq two
  obtain ⟨j2,hj2,z2,b2⟩ := second_row hq two hj1 z1
  have ne21 : j2 ≠ j1 := by
    intro eq
    subst eq
    exact refs_mid_taken hj1 z2
  have r2 (i : Nat) (hi : i < 128) : refs (hdrRam m q) i = refs m i := refs_header hq hi
  refine ⟨j1,j2,⟨hj1,hj2,ne21,(r2 j1 hj1).symm.trans z1,
      (r2 j2 hj2).symm.trans ((refs_mid hj1 hj2 ne21).symm.trans z2),
      fun i hi h => b1 i hi ((r2 i (by omega)).trans h),
      fun i hi ne h => b2 i hi ((refs_mid hj1 (by omega) ne).trans ((r2 i (by omega)).trans h))⟩,
    z1,b1,z2,b2⟩

theorem allocRam_frame (hq : q < 16) (h1 : j < 128) (h2 : k < 128) :
    Frame (Window 0x123fea8 40) m (allocRam m q j k) := by
  have a := Direct.FsRun.pipe_nat hq
  have b := row_inside h1
  have c := row_inside h2
  have f1 : Frame (Window 0x123fea8 40) m (hdrRam m q) :=
    (writeHeader_frame m (a := pipeAddr lm q) (by omega)).mono fun p hp w => by
      unfold Window at hp w; omega
  have f2 : Frame (Window 0x123fea8 40) (hdrRam m q)
      (writeEnd (hdrRam m q) (openFileAddr lm j) q false) :=
    (writeEnd_frame (hdrRam m q) (a := openFileAddr lm j) q false (by omega)).mono
      fun p hp w => by unfold Window at hp w; omega
  have f3 : Frame (Window 0x123fea8 40) (writeEnd (hdrRam m q) (openFileAddr lm j) q false)
      (midRam m q j) :=
    Direct.BootPT.store_frame _ _ _ ⟨by decide,fun p hp => by
      unfold Window at hp; simp only [BitVec.reduceToNat]; omega⟩
  have f4 : Frame (Window 0x123fea8 40) (midRam m q j)
      (writeEnd (midRam m q j) (openFileAddr lm k) q true) :=
    (writeEnd_frame (midRam m q j) (a := openFileAddr lm k) q true (by omega)).mono
      fun p hp w => by unfold Window at hp w; omega
  have f5 : Frame (Window 0x123fea8 40) (writeEnd (midRam m q j) (openFileAddr lm k) q true)
      (allocRam m q j k) :=
    Direct.BootPT.store_frame _ _ _ ⟨by decide,fun p hp => by
      unfold Window at hp; simp only [BitVec.reduceToNat]; omega⟩
  exact (((f1.trans f2).trans f3).trans f4).trans f5

theorem probeHeaderA {y z : View} (e : Direct.FsRun.Create.Entered 0x123fea8 y z) (hq : q < 16)
    (qfree : used z.ram q = 0) (qbusy : ∀ i, i < q → used z.ram i ≠ 0)
    (out : ∀ r : Fin 4, r.val = q → ¬ U r) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) ((7*q+4) + 7) z (fun a => a.pc = 0x202480 ∧
      a.regs[11] = 0x211d60 ∧ a.regs[14] = 0 ∧ a.regs[9] = bump q ∧ a.regs[10] = 0 ∧
      KeepsRegs [3,9,10,11,14] z.regs a.regs ∧ a.ram = hdrRam z.ram q) := by
  refine (FsRecovery.Close.ReleaseP.ofJournal (U := U)
    (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRun.Create.pipe_found e.pc e.index hq
      qbusy qfree)).bind fun a1 h1 => ?_
  obtain ⟨p1,r9,r10,r11,k1,m1⟩ := h1
  have cnt : a1.regs[1] = 0x100000001 := (k1 1 (by decide) (by decide)).trans e.counters
  refine (headerA (U := U) p1 hq r11 cnt out).weaken fun a2 h2 => ?_
  obtain ⟨p2,r11b,r14b,k2,m2⟩ := h2
  refine ⟨p2,r11b,r14b,(k2 9 (by decide) (by decide)).trans r9,
    (k2 10 (by decide) (by decide)).trans r10,?_,by rw [m2,m1]; rfl⟩
  intro r hr free
  simp at free
  exact (k2 r hr (by simp [free.1,free.2.2.2.1,free.2.2.2.2])).trans
    (k1 r hr (by simp [free.2.1,free.2.2.1,free.2.2.2.1]))

theorem readerA {a : View} (pc : a.pc = 0x202480) (r11 : a.regs[11] = 0x211d60)
    (r14 : a.regs[14] = 0) (r9 : a.regs[9] = bump q) (src : a.regs[2] = 0x300000001)
    (rd : a.regs[7] = 0x123fee0) (hj : j < 128) (free : refs a.ram j = 0)
    (busy : ∀ i < j, refs a.ram i ≠ 0) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) ((9*j+3) + (7 + 4)) a (fun b =>
      b.pc = 0x2024d0 ∧ b.regs[11] = 0x211d60 ∧ b.regs[14] = 0 ∧
      KeepsRegs [3,11,14,15] a.regs b.regs ∧
      b.ram = memStore (writeEnd a.ram (openFileAddr lm j) q false) 0x123fee0
        (BitVec.ofNat 32 j)) := by
  refine (FsRecovery.Close.ReleaseP.ofJournal (U := U)
    (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRun.Create.seek_file (w := false)
      (by rw [pc]; rfl) r11 r14 hj busy)).bind fun a3 h3 => ?_
  refine ((hitA hj h3 free r9 src).mono fun _ hp => FsRecovery.Close.ReleaseAll.of hp).bind
    fun a4 h4 => ?_
  have pc4 : a4.pc = 0x2024be := by rw [h4.pc]; rfl
  have rd4 : a4.regs[7] = 0x123fee0 := (h4.rest 7 (by decide) (by decide)).trans rd
  refine ((saveReaderA pc4 rd4 h4.index).mono
    fun _ hp => FsRecovery.Close.ReleaseAll.of hp).weaken fun b h5 => ?_
  obtain ⟨p5,r11c,r14c,k5,m5⟩ := h5
  refine ⟨p5,r11c,r14c,?_,by rw [m5,h4.ram]⟩
  intro r hr freeR
  simp at freeR
  exact (k5 r hr (by simp [freeR.2.1,freeR.2.2.1])).trans
    (h4.rest r hr (by simp [freeR.1,freeR.2.1,freeR.2.2.1,freeR.2.2.2]))

theorem writerA {a : View} (pc : a.pc = 0x2024d0) (r11 : a.regs[11] = 0x211d60)
    (r14 : a.regs[14] = 0) (r9 : a.regs[9] = bump q) (src : a.regs[8] = 0x400000001)
    (wr : a.regs[6] = 0x123fee4) (r10 : a.regs[10] = 0) (hj : j < 128)
    (free : refs a.ram j = 0) (busy : ∀ i < j, refs a.ram i ≠ 0) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) ((9*j+3) + (7 + 4)) a (fun b =>
      b.pc = 0x202512 ∧ b.regs[0] = 0 ∧ KeepsRegs [0,3,11,14,15] a.regs b.regs ∧
      b.ram = memStore (writeEnd a.ram (openFileAddr lm j) q true) 0x123fee4
        (BitVec.ofNat 32 j)) := by
  refine (FsRecovery.Close.ReleaseP.ofJournal (U := U)
    (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRun.Create.seek_file (w := true)
      (by rw [pc]; rfl) r11 r14 hj busy)).bind fun a3 h3 => ?_
  refine ((hitA hj h3 free r9 src).mono fun _ hp => FsRecovery.Close.ReleaseAll.of hp).bind
    fun a4 h4 => ?_
  have pc4 : a4.pc = 0x202423 := by rw [h4.pc]; rfl
  have wr4 : a4.regs[6] = 0x123fee4 := (h4.rest 6 (by decide) (by decide)).trans wr
  have z4 : a4.regs[10] = 0 := (h4.rest 10 (by decide) (by decide)).trans r10
  refine ((saveWriterA pc4 wr4 h4.index z4).mono
    fun _ hp => FsRecovery.Close.ReleaseAll.of hp).weaken fun b h5 => ?_
  obtain ⟨p5,ax5,k5,m5⟩ := h5
  refine ⟨p5,ax5,?_,by rw [m5,h4.ram]⟩
  intro r hr freeR
  simp at freeR
  exact (k5 r hr (by simp [freeR.1])).trans
    (h4.rest r hr (by simp [freeR.2.1,freeR.2.2.1,freeR.2.2.2.1,freeR.2.2.2.2]))

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
