import Kernel.Proofs.ProcessFilePoolPipeHit

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

copy_replay Kernel.Proofs.FilePoolPipe [
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.Pool.protect
] in
  Kernel.Proofs.Registry.PC.DescFJournal.Checked.SlotModel.FsRun.Count.exhausted
  Kernel.Proofs.Registry.PC.DescFJournal.Checked.SlotModel.FsRun.Create.no_pipe
  Kernel.Proofs.Registry.PC.DescFJournal.Checked.SlotModel.FsRun.Create.seek_file
  Kernel.Proofs.Registry.PC.DescFJournal.Checked.SlotModel.FsRun.Create.restore

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.Pool
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open Kernel.Proofs.Direct.ProcessFilePool (Headers Slots IncludeHeaders)
open Kernel.Proofs.Direct.FsRun.Create (refs used)
open Kernel.Proofs.Direct.ProcessOutside
open Kernel.Proofs.KernelObjects.FdPipe (procAddr slotAddr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1700000
set_option pp.structureInstances false
local notation "lm" => Direct.FsRun.lm

open Kernel.Proofs.Direct.FsRun (writeEnd)

variable {m : Ram} {U : Fin 4 → Prop} {q j j1 j2 : Nat}

theorem journal {n : Nat} {x : View} {Q : View → Prop}
    (h : OtherCert (protect (fun p =>
      Registry.PC.Journal.kept p ∨ Window 0x62a9c0 22 p)) n x Q) :
    OtherCert (Region m U) n x Q :=
  narrow (ofJournal h)

theorem readerA {a : View} (pc : a.pc = 0x202480) (r11 : a.regs[11] = 0x211d60)
    (r14 : a.regs[14] = 0) (r9 : a.regs[9] = bump q) (src : a.regs[2] = 0x300000001)
    (rd : a.regs[7] = 0x123fee0) (hj : j < 128) (vacant : refs m j = 0) (free : refs a.ram j = 0)
    (busy : ∀ i < j, refs a.ram i ≠ 0) :
    OtherCert (Region m U) ((9*j+3) + (7 + 4)) a (fun b =>
      b.pc = 0x2024d0 ∧ b.regs[11] = 0x211d60 ∧ b.regs[14] = 0 ∧
      KeepsRegs [3,11,14,15] a.regs b.regs ∧
      b.ram = memStore (writeEnd a.ram (openFileAddr lm j) q false) 0x123fee0
        (BitVec.ofNat 32 j)) := by
  refine (journal (U := U) (m := m)
    (Kernel.Proofs.FilePoolPipe.Kernel.Proofs.Registry.PC.DescFJournal.Checked.SlotModel.FsRun.Create.seek_file (w := false)
      (by rw [pc]; rfl) r11 r14 hj busy)).bind fun a3 h3 => ?_
  refine (Pool.hitA (U := U) m hj h3 free vacant r9 src).bind
    fun a4 h4 => ?_
  have pc4 : a4.pc = 0x2024be := by rw [h4.pc]; rfl
  have rd4 : a4.regs[7] = 0x123fee0 := (h4.rest 7 (by decide) (by decide)).trans rd
  refine (fromAll (U := U) (m := m)
    (Kernel.Proofs.FilePoolPipe.Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.saveReaderA pc4 rd4 h4.index)).weaken fun b h5 => ?_
  obtain ⟨p5,r11c,r14c,k5,m5⟩ := h5
  refine ⟨p5,r11c,r14c,?_,by rw [m5,h4.ram]⟩
  intro r hr freeR
  simp at freeR
  exact (k5 r hr (by simp [freeR.2.1,freeR.2.2.1])).trans
    (h4.rest r hr (by simp [freeR.1,freeR.2.1,freeR.2.2.1,freeR.2.2.2]))

theorem writerA {a : View} (pc : a.pc = 0x2024d0) (r11 : a.regs[11] = 0x211d60)
    (r14 : a.regs[14] = 0) (r9 : a.regs[9] = bump q) (src : a.regs[8] = 0x400000001)
    (wr : a.regs[6] = 0x123fee4) (r10 : a.regs[10] = 0) (hj : j < 128) (vacant : refs m j = 0)
    (free : refs a.ram j = 0) (busy : ∀ i < j, refs a.ram i ≠ 0) :
    OtherCert (Region m U) ((9*j+3) + (7 + 4)) a (fun b =>
      b.pc = 0x202512 ∧ b.regs[0] = 0 ∧ KeepsRegs [0,3,11,14,15] a.regs b.regs ∧
      b.ram = memStore (writeEnd a.ram (openFileAddr lm j) q true) 0x123fee4
        (BitVec.ofNat 32 j)) := by
  refine (journal (U := U) (m := m)
    (Kernel.Proofs.FilePoolPipe.Kernel.Proofs.Registry.PC.DescFJournal.Checked.SlotModel.FsRun.Create.seek_file (w := true)
      (by rw [pc]; rfl) r11 r14 hj busy)).bind fun a3 h3 => ?_
  refine (Pool.hitA (U := U) m hj h3 free vacant r9 src).bind
    fun a4 h4 => ?_
  have pc4 : a4.pc = 0x202423 := by rw [h4.pc]; rfl
  have wr4 : a4.regs[6] = 0x123fee4 := (h4.rest 6 (by decide) (by decide)).trans wr
  have z4 : a4.regs[10] = 0 := (h4.rest 10 (by decide) (by decide)).trans r10
  refine (fromAll (U := U) (m := m)
    (Kernel.Proofs.FilePoolPipe.Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.saveWriterA pc4 wr4 h4.index z4)).weaken fun b h5 => ?_
  obtain ⟨p5,ax5,k5,m5⟩ := h5
  refine ⟨p5,ax5,?_,by rw [m5,h4.ram]⟩
  intro r hr freeR
  simp at freeR
  exact (k5 r hr (by simp [freeR.1])).trans
    (h4.rest r hr (by simp [freeR.2.1,freeR.2.2.1,freeR.2.2.2.1,freeR.2.2.2.2]))

theorem allocWith {y z : View} (e : Direct.FsRun.Create.Entered 0x123fea8 y z)
    (rd : z.regs[7] = 0x123fee0) (wr : z.regs[6] = 0x123fee4)
    (target : memLoad y.ram (0x123fea8+32) 64 = 0x202d8e)
    (hq : q < 16) (qfree : used z.ram q = 0) (qbusy : ∀ i, i < q → used z.ram i ≠ 0)
    (same : ∀ k, k < 128 → refs m k = refs z.ram k)
    (rows : Rows2 z.ram j1 j2)
    (z1 : refs (hdrRam z.ram q) j1 = 0) (b1 : ∀ i < j1, refs (hdrRam z.ram q) i ≠ 0)
    (z2 : refs (midRam z.ram q j1) j2 = 0) (b2 : ∀ i < j2, refs (midRam z.ram q j1) i ≠ 0)
    (out : ∀ r : Fin 4, r.val = q → ¬ U r) :
    OtherCert (Region m U) (allocCost q j1 j2) z
      (fun w => ∃ v, Direct.FsRun.Create.Returned 0x123fea8 0x202d8e y v w ∧ v.regs[0] = 0 ∧
        v.ram = allocRam z.ram q j1 j2 ∧ v.regs[12] = z.regs[12] ∧
        v.regs[13] = z.regs[13]) := by
  unfold allocCost
  refine (narrow (m := m) (Kernel.Proofs.FilePoolPipe.Kernel.Proofs.Direct.SlotModel.VisitDescriptor.PF.probeHeaderA e hq qfree qbusy out)).bind fun a2 h2 => ?_
  obtain ⟨p2,r11,r14,r9,r10,k2,m2⟩ := h2
  have src2 : a2.regs[2] = 0x300000001 := (k2 2 (by decide) (by decide)).trans e.reader
  have rd2 : a2.regs[7] = 0x123fee0 := (k2 7 (by decide) (by decide)).trans rd
  refine (Pool.readerA (U := U) (m := m) (q := q) p2 r11 r14 r9 src2 rd2 rows.lt1
    ((same _ rows.lt1).trans rows.free1) (by rw [m2]; exact z1)
    (by rw [m2]; exact b1)).bind fun a5 h5 => ?_
  obtain ⟨p5,r11c,r14c,k5,m5⟩ := h5
  have mem5 : a5.ram = midRam z.ram q j1 := by rw [m5,m2]; rfl
  have r9c : a5.regs[9] = bump q := (k5 9 (by decide) (by decide)).trans r9
  have src5 : a5.regs[8] = 0x400000001 := (k5 8 (by decide) (by decide)).trans
    ((k2 8 (by decide) (by decide)).trans e.writer)
  have wr5 : a5.regs[6] = 0x123fee4 := (k5 6 (by decide) (by decide)).trans
    ((k2 6 (by decide) (by decide)).trans wr)
  have r10c : a5.regs[10] = 0 := (k5 10 (by decide) (by decide)).trans r10
  refine (Pool.writerA (U := U) (m := m) (q := q) p5 r11c r14c r9c src5 wr5 r10c rows.lt2
    ((same _ rows.lt2).trans rows.free2) (by rw [mem5]; exact z2)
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
  refine (journal (U := U) (m := m)
    (Kernel.Proofs.FilePoolPipe.Kernel.Proofs.Registry.PC.DescFJournal.Checked.SlotModel.FsRun.Create.restore p8 sp8 sstack
      (by decide) words)).weaken fun w hw => ⟨a8,hw,ax8,mem8,?_,?_⟩
  · exact keep 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact keep 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2.Pool
