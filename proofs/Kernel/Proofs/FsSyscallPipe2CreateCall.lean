import Kernel.Proofs.FsSyscallPipe2Created

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll ReleaseP)
open Kernel.Proofs.KernelObjects.FdPipe.PipeCreate (freeCount firstPipe)
open Kernel.Proofs.Direct.FsRun.Create (refs used)
open Kernel.Proofs.Direct.FsRun.Count (emfile)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
local notation "lm" => Direct.FsRun.lm

variable {m m' : Ram} {x : View} {q j1 j2 : Nat} {U : Fin 4 → Prop}

theorem firstPipe_congr : ∀ {n i : Nat}, (∀ k, i ≤ k → k < i+n → used m' k = used m k) →
    firstPipe m' i n = firstPipe m i n
  | 0, _, _ => rfl
  | n+1, i, h => by
    rw [firstPipe,firstPipe]
    have e : memLoad m' (Kernel.Proofs.KernelObjects.FdPipe.PipeCreate.pipeAddr i) 32 =
        memLoad m (Kernel.Proofs.KernelObjects.FdPipe.PipeCreate.pipeAddr i) 32 :=
      h i (Nat.le_refl _) (by omega)
    rw [e,firstPipe_congr (fun k a b => h k (by omega) (by omega))]

theorem Rows2.congr (same : ∀ i, i < 128 → refs m' i = refs m i) (h : Rows2 m j1 j2) :
    Rows2 m' j1 j2 :=
  ⟨h.lt1,h.lt2,h.ne,(same _ h.lt1).trans h.free1,(same _ h.lt2).trans h.free2,
    fun i hi e => h.busy1 i hi ((same i (by have := h.lt1; omega)).symm.trans e),
    fun i hi ne e => h.busy2 i hi ne ((same i (by have := h.lt2; omega)).symm.trans e)⟩

theorem dstack : Inside Direct.Workspace 0x123fea8 40 :=
  ⟨by decide,by decide,fun b l u => .inr (.inl ⟨by simp only [BitVec.reduceToNat] at l; omega,
    by simp only [BitVec.reduceToNat] at u; omega⟩)⟩

theorem frame_saved (x : View) :
    Frame (fun p => ¬ Window 0x123fea8 32 p) x.ram (Direct.FsRun.Create.saved 0x123fea8 x) :=
  Direct.FsRun.Create.saved_frame dstack x

theorem used_saved {k : Nat} (hk : k < 16) :
    used (Direct.FsRun.Create.saved 0x123fea8 x) k = used x.ram k := by
  have a := Direct.FsRun.pipe_nat hk
  exact (frame_saved x).load ⟨by omega,by omega,fun p lo hi w => by unfold Window at w; omega⟩

theorem refs_saved {k : Nat} (hk : k < 128) :
    refs (Direct.FsRun.Create.saved 0x123fea8 x) k = refs x.ram k := by
  have a := row_inside hk
  exact (frame_saved x).load ⟨by omega,by omega,fun p lo hi w => by unfold Window at w; omega⟩

def allocCost (q j1 j2 : Nat) : Nat :=
  ((7*q+4) + 7) + (((9*j1+3) + (7 + 4)) + (((9*j2+3) + (7 + 4)) + 5))

theorem allocWith {y z : View} (e : Direct.FsRun.Create.Entered 0x123fea8 y z)
    (rd : z.regs[7] = 0x123fee0) (wr : z.regs[6] = 0x123fee4)
    (target : memLoad y.ram (0x123fea8+32) 64 = 0x202d8e)
    (hq : q < 16) (qfree : used z.ram q = 0) (qbusy : ∀ i, i < q → used z.ram i ≠ 0)
    (rows : Rows2 z.ram j1 j2)
    (z1 : refs (hdrRam z.ram q) j1 = 0) (b1 : ∀ i < j1, refs (hdrRam z.ram q) i ≠ 0)
    (z2 : refs (midRam z.ram q j1) j2 = 0) (b2 : ∀ i < j2, refs (midRam z.ram q j1) i ≠ 0)
    (out : ∀ r : Fin 4, r.val = q → ¬ U r) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) (allocCost q j1 j2) z
      (fun w => ∃ v, Direct.FsRun.Create.Returned 0x123fea8 0x202d8e y v w ∧ v.regs[0] = 0 ∧
        v.ram = allocRam z.ram q j1 j2 ∧ v.regs[12] = z.regs[12] ∧
        v.regs[13] = z.regs[13]) := by
  unfold allocCost
  refine (probeHeaderA e hq qfree qbusy out).bind fun a2 h2 => ?_
  obtain ⟨p2,r11,r14,r9,r10,k2,m2⟩ := h2
  have src2 : a2.regs[2] = 0x300000001 := (k2 2 (by decide) (by decide)).trans e.reader
  have rd2 : a2.regs[7] = 0x123fee0 := (k2 7 (by decide) (by decide)).trans rd
  refine (readerA (q := q) p2 r11 r14 r9 src2 rd2 rows.lt1 (by rw [m2]; exact z1)
    (by rw [m2]; exact b1)).bind fun a5 h5 => ?_
  obtain ⟨p5,r11c,r14c,k5,m5⟩ := h5
  have mem5 : a5.ram = midRam z.ram q j1 := by rw [m5,m2]; rfl
  have r9c : a5.regs[9] = bump q := (k5 9 (by decide) (by decide)).trans r9
  have src5 : a5.regs[8] = 0x400000001 := (k5 8 (by decide) (by decide)).trans
    ((k2 8 (by decide) (by decide)).trans e.writer)
  have wr5 : a5.regs[6] = 0x123fee4 := (k5 6 (by decide) (by decide)).trans
    ((k2 6 (by decide) (by decide)).trans wr)
  have r10c : a5.regs[10] = 0 := (k5 10 (by decide) (by decide)).trans r10
  refine (writerA (q := q) p5 r11c r14c r9c src5 wr5 r10c rows.lt2 (by rw [mem5]; exact z2)
    (by rw [mem5]; exact b2)).bind fun a8 h8 => ?_
  obtain ⟨p8,ax8,k8,m8⟩ := h8
  have mem8 : a8.ram = allocRam z.ram q j1 j2 := by rw [m8,mem5]; rfl
  have keep (r : Nat) (hr : r < 32) (n0 : r ≠ 0) (n3 : r ≠ 3) (n9 : r ≠ 9) (n10 : r ≠ 10)
      (n11 : r ≠ 11) (n14 : r ≠ 14) (n15 : r ≠ 15) : a8.regs[r] = z.regs[r] :=
    (k8 r hr (by simp [n0,n3,n11,n14,n15])).trans ((k5 r hr (by simp [n3,n11,n14,n15])).trans
      (k2 r hr (by simp [n3,n9,n10,n11,n14])))
  have sp8 : a8.regs[4] = 0x123fea8 :=
    (keep 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans e.sp
  have sstack : Inside Workspace 0x123fea8 40 :=
    ⟨by decide,by decide,fun b l u => .inr (.inl ⟨by simp only [BitVec.reduceToNat] at l; omega,
      by simp only [BitVec.reduceToNat] at u; omega⟩)⟩
  have words : Direct.FsRun.Create.Words 0x123fea8 0x202d8e y a8.ram := by
    have w0 := Direct.FsRun.Create.saved_words dstack target
    rw [← e.ram] at w0
    rw [mem8]
    exact w0.frame dstack (allocRam_frame hq rows.lt1 rows.lt2)
  refine (FsRecovery.Close.ReleaseP.ofJournal (U := U)
    (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRun.Create.restore p8 sp8 sstack
      (by decide) words)).weaken fun w hw => ⟨a8,hw,ax8,mem8,?_,?_⟩
  · exact keep 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact keep 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)

structure CreateDone (x w : View) : Prop where
  pc : w.pc = 0x202d8e
  sp : w.regs[4] = 0x123fed0
  bx : w.regs[3] = x.regs[3]
  bp : w.regs[5] = x.regs[5]
  r12 : w.regs[12] = x.regs[12]
  r13 : w.regs[13] = x.regs[13]
  r14 : w.regs[14] = x.regs[14]
  r15 : w.regs[15] = x.regs[15]
  result : (w.regs[0] = emfile ∧ Frame (fun p => ¬ Window 0x123fea8 32 p) x.ram w.ram) ∨
    ∃ q j1 j2, firstPipe x.ram 0 16 = some q ∧ Rows2 x.ram j1 j2 ∧ w.regs[0] = 0 ∧
      w.ram = allocRam (Direct.FsRun.Create.saved 0x123fea8 x) q j1 j2

theorem enteredA (pc : x.pc = 0x2023c0) (sp : x.regs[4] = 0x123fec8)
    (enough : ¬ freeCount x.ram 128 < 2) :
    Kernel.Proofs.Registry.PC.Avoid.Cert (ReleaseP U) (518 + 10) x (fun z => ∃ y,
      Direct.FsRun.Create.Entered 0x123fea8 y z ∧ y.ram = x.ram ∧
      KeepsRegs [0,1] x.regs y.regs ∧ y.regs[0] = emfile) := by
  refine (FsRecovery.Close.ReleaseP.ofJournal (U := U)
    (Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.FsRun.Count.run pc)).bind fun y h => ?_
  refine ((enterA (h.pc.trans (ite_eq_right enough)) ((h.rest 4 (by decide) (by decide)).trans sp)).mono
    fun _ hp => FsRecovery.Close.ReleaseAll.of hp).weaken fun z e => ⟨y,e,h.ram,h.rest,h.ax⟩

theorem saved_eq {y : View} (ram : y.ram = x.ram) (keep : KeepsRegs [0,1] x.regs y.regs) :
    Direct.FsRun.Create.saved 0x123fea8 y = Direct.FsRun.Create.saved 0x123fea8 x := by
  unfold Direct.FsRun.Create.saved
  rw [ram,keep 3 (by decide) (by decide),keep 5 (by decide) (by decide),
    keep 14 (by decide) (by decide),keep 15 (by decide) (by decide)]

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
