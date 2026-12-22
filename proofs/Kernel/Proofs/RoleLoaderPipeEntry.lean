import Kernel.Proofs.RoleLoaderPipeSites
import Kernel.Proofs.RoleLoaderCalls
import Kernel.Proofs.RoleLoaderWrapper
import Kernel.Proofs.PrepCertExtra

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem ip208201 : Site 0x208201 (PrepCert.Form.move32X 0x41 0xd6) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208204 : Site 0x208204 (PrepCert.Form.move32X 0x41 0xf7) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip208207 : Site 0x208207 (PrepCert.Form.move32X 0x41 0xfc) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

structure PipeRegs (p : Fin 4) (y : View) : Prop where
  bp : y.regs[5] = 0x123ffc0
  reader : y.regs[12] = bump (ends p).reader.val
  rd : y.regs[15] = bump (ends p).rd.val
  writer : y.regs[14] = bump (ends p).writer.val
  wr : y.regs[3] = bump (ends p).wr.val

structure CreateCall (p : Fin 4) (x y : View) : Prop extends PipeRegs p y where
  pc : y.pc = 0x2023c0
  sp : y.regs[4] = 0x123ff88
  readOut : y.regs[7] = 0x123ff98
  writeOut : y.regs[6] = 0x123ff9c
  fetch : memLoad y.ram 0x123ff88 64 = 0x208217
  words : SpillWords x (pipePc (p.val+1)) y.ram
  frame : Frame (fun a => ¬ Window 0x123ff88 72 a) x.ram y.ram

variable {p : Fin 4} {x y z t : View}

theorem pipe_cast {n : Nat} (i : Fin n) (small : n ≤ 32) :
    ((bump i.val).setWidth 32).setWidth 64 = bump i.val := by
  apply BitVec.eq_of_toNat_eq
  simp only [bump,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

theorem PipeRegs.kept (r : PipeRegs p x)
    (f : KeepsRegs [0,1,2,4,8,9,10,11] x.regs y.regs) : PipeRegs p y :=
  ⟨(f 5 (by decide) (by decide)).trans r.bp,(f 12 (by decide) (by decide)).trans r.reader,
    (f 15 (by decide) (by decide)).trans r.rd,(f 14 (by decide) (by decide)).trans r.writer,
    (f 3 (by decide) (by decide)).trans r.wr⟩

theorem PipeCall.words (c : PipeCall p x y) :
    SpillWords x (pipePc (p.val+1)) (memStore (spill y) 0x123ff88 0x208217#64) := by
  have w := spill_words (x := y) c.toPushed.word
  have saved : SpillWords x (pipePc (p.val+1)) (spill y) :=
    ⟨w.bx.trans (c.regs 3 (by decide) (by decide)),
     w.r12.trans (c.regs 12 (by decide) (by decide)),
     w.r14.trans (c.regs 14 (by decide) (by decide)),
     w.r15.trans (c.regs 15 (by decide) (by decide)),
     w.bp.trans (c.regs 5 (by decide) (by decide)),w.target⟩
  apply saved.frame
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
  intro a ha lo hi
  simp only [BitVec.reduceToNat] at lo hi
  unfold Window at ha
  omega

theorem PipeCall.create_frame (c : PipeCall p x y) :
    Frame (fun a => ¬ Window 0x123ff88 72 a) x.ram
      (memStore (spill y) 0x123ff88 0x208217#64) := by
  refine Frame.afterWrite _ _ _ ((c.toPushed.frame.mono ?_).trans ((spill_frame y).mono ?_))
    (by decide) ?_
  · intro a ha
    unfold Window at ha ⊢
    omega
  · intro a ha
    unfold Window at ha ⊢
    omega
  · intro a ha lo hi
    exact ha ⟨lo,by simp only [BitVec.reduceToNat] at hi; omega⟩

theorem create_setup (c : PipeCall p x y) (h : Spilled .pipe y z) :
    Cert 8 z (CreateCall p x) := by
  have reader := (h.regs 7 (by decide) (by decide)).trans c.reader
  have rd := (h.regs 6 (by decide) (by decide)).trans c.rd
  have writer := (h.regs 2 (by decide) (by decide)).trans c.writer
  have wr := (h.regs 1 (by decide) (by decide)).trans c.wr
  have pc : z.pc = 0x2081fb := h.pc
  apply Cert.atPc pc
  loader_pipe_sub [h.sp]
  reg_step ip208201 with [PrepCert.Form.move32X]
  reg_step ip208204 with [PrepCert.Form.move32X]
  reg_step ip208207 with [PrepCert.Form.move32X]
  loader_pipe_lea [h.bp]
  rw [h.mem]
  apply Cert.done
  refine ⟨⟨?_,?_,?_,?_,?_⟩,rfl,by simp,by simp,by simp,word64_at _ _ _,c.words,c.create_frame⟩
  · simpa using h.bp
  · simpa [reader] using pipe_cast (ends p).reader (by decide)
  · simpa [rd] using pipe_cast (ends p).rd (by decide)
  · simpa [writer] using pipe_cast (ends p).writer (by decide)
  · simpa [wr] using pipe_cast (ends p).wr (by decide)

theorem create_entry (p : Fin 4) (pc : x.pc = pipePc p.val) (sp : x.regs[4] = 0x123ffd0) :
    Cert 19 x (CreateCall p x) := by
  refine (pipe_call p pc sp).bind (m := 14) fun y c => ?_
  exact (Wrapper.save .pipe c.pc c.sp).bind (m := 8) fun _ h => create_setup c h

end Kernel.Proofs.Direct.RoleLoader
