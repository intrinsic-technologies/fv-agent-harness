import Kernel.Proofs.SysCallDup2Empty

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid counted file flags Stack Caller)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {x y : View} {p : Fin 16} {ret : Addr}

def emptyRam (x y : View) (p : Fin 16) : Ram :=
  Fcntl.put (counted (frame (x.regs[4]-40) y) (file y.ram p y.regs[6])) p x.regs[2]
    (((file y.ram p y.regs[6]).setWidth 64).setWidth 16)
    (((flags y.ram p y.regs[6]).setWidth 64).setWidth 8 &&& 2)

theorem stackArea48 {sp : Addr} (h : Stack sp) : Inside Workspace (sp-40) 48 := by
  unfold Stack at h
  have eq : (sp-40).toNat = sp.toNat - 40 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 40 ≤ sp.toNat; omega))]
    rfl
  exact ⟨by omega,by omega,fun _ _ _ => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem emptyPath (b : Body x y) (c : Caller x p ret) (small6 : x.regs[6].toNat < 32)
    (small2 : x.regs[2].toNat < 32) (ok : Valid (file x.ram p x.regs[6]))
    (empty : file x.ram p x.regs[2] = 0) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll 26 y (fun z => z.pc = ret ∧
      z.regs[4] = x.regs[4]+8 ∧ z.regs[0] = x.regs[2] ∧ KeepsRegs [0,1,4] x.regs z.regs ∧
      z.ram = emptyRam x y p) := by
  obtain ⟨area,low⟩ := stackArea c.stack
  have area48 := stackArea48 c.stack
  have y4 : y.regs[4] = x.regs[4] := b.regs 4 (by decide) (by decide)
  have y7 : y.regs[7] = procAddr p := (b.regs 7 (by decide) (by decide)).trans c.arg
  have y6 : y.regs[6] = x.regs[6] := b.regs 6 (by decide) (by decide)
  have y2 : y.regs[2] = x.regs[2] := b.regs 2 (by decide) (by decide)
  have sp_y : y.regs[4] = (x.regs[4]-40)+40 := y4.trans (BitVec.sub_add_cancel _ _).symm
  have small6' : y.regs[6].toNat < 32 := by rw [y6]; exact small6
  have small2' : y.regs[2].toNat < 32 := by rw [y2]; exact small2
  have okn : Valid (file y.ram p y.regs[6]) := by rw [b.ram,y6]; exact ok
  have word : memLoad y.ram ((x.regs[4]-40)+40) 64 = ret := by
    rw [BitVec.sub_add_cancel,b.ram]; exact c.word
  have w0 : Words (x.regs[4]-40) ret y (frame (x.regs[4]-40) y) := frame_words area48 word
  refine AvoidCert.bind (k := 20) (pushes b.pc sp_y area low) ?_
  intro z1 h1
  refine AvoidCert.bind (k := 17) (loads h1 y7 small6' area low) ?_
  intro z2 h2
  have d2 : z2.regs[7] = procAddr p := (h2.keep 7 (by decide) (by decide)).trans y7
  have r2 : z2.regs[2] = y.regs[2] := h2.keep 2 (by decide) (by decide)
  have s2 : z2.regs[2].toNat < 32 := by rw [r2]; exact small2'
  refine AvoidCert.bind (k := 13) (acquireAvoid h2.pc h2.bx okn d2 s2) ?_
  rintro z3 ⟨pc3,keep3,ram3,slot3⟩
  have d3 : z3.regs[7] = procAddr p := (keep3 7 (by decide) (by decide)).trans d2
  have r3 : z3.regs[2] = y.regs[2] := (keep3 2 (by decide) (by decide)).trans r2
  have s3 : z3.regs[2].toNat < 32 := by rw [r3]; exact small2'
  have empty3 : file z3.ram p z3.regs[2] = 0 := by
    have e : file z3.ram p z3.regs[2] = file z2.ram p z2.regs[2] := by
      show memLoad z3.ram (slotAddr (procAddr p) z3.regs[2]) 16 = file z2.ram p z2.regs[2]
      rw [← d3]
      exact slot3
    rw [e,h2.ram,r2,frame_file area low y p small2',b.ram,y2]
    exact empty
  refine AvoidCert.bind (k := 10) (target pc3 d3 s3) ?_
  rintro z4 ⟨pc4,ax4,keep4,ram4⟩
  rw [ite_eq_left empty3] at pc4
  have d4 : z4.regs[7] = procAddr p := (keep4 7 (by decide) (by decide)).trans d3
  have r4 : z4.regs[2] = y.regs[2] := (keep4 2 (by decide) (by decide)).trans r3
  have s4 : z4.regs[2].toNat < 32 := by rw [r4]; exact small2'
  refine AvoidCert.bind (k := 6) (install pc4 d4 s4) ?_
  rintro z5 ⟨pc5,ax5,keep5,ram5⟩
  have bx4 : z4.regs[3] = (file y.ram p y.regs[6]).setWidth 64 :=
    (keep4 3 (by decide) (by decide)).trans ((keep3 3 (by decide) (by decide)).trans h2.bx)
  have r14 : z4.regs[14] = (flags y.ram p y.regs[6]).setWidth 64 :=
    (keep4 14 (by decide) (by decide)).trans ((keep3 14 (by decide) (by decide)).trans h2.r14)
  have mem5 : z5.ram = emptyRam x y p := by
    rw [ram5,ram4,ram3,h2.ram,r4,bx4,r14,y2]
    rfl
  have w5 : Words (x.regs[4]-40) ret y z5.ram := by
    refine w0.frame area48 ?_
    rw [ram5,ram4,ram3,h2.ram]
    exact stores_keep low okn s4 _ _ _
  have sp5 : z5.regs[4] = x.regs[4]-40 :=
    (keep5 4 (by decide) (by decide)).trans ((keep4 4 (by decide) (by decide)).trans
      ((keep3 4 (by decide) (by decide)).trans h2.sp))
  refine (restore pc5 sp5 area48 c.low w5).weaken ?_
  intro z hz
  refine ⟨hz.pc,?_,?_,?_,hz.ram.trans mem5⟩
  · rw [hz.sp]
    bv_omega
  · exact (hz.keep 0 (by decide) (by decide)).trans (ax5.trans (r4.trans y2))
  · intro j hj ne
    simp at ne
    by_cases h3 : j = 3
    · subst h3; exact hz.bx.trans (b.regs 3 (by decide) (by decide))
    by_cases h5 : j = 5
    · subst h5; exact hz.bp.trans (b.regs 5 (by decide) (by decide))
    by_cases h12 : j = 12
    · subst h12; exact hz.r12.trans (b.regs 12 (by decide) (by decide))
    by_cases h14 : j = 14
    · subst h14; exact hz.r14.trans (b.regs 14 (by decide) (by decide))
    by_cases h15 : j = 15
    · subst h15; exact hz.r15.trans (b.regs 15 (by decide) (by decide))
    exact (hz.keep j hj (by simp; omega)).trans ((keep5 j hj (by simp; omega)).trans
      ((keep4 j hj (by simp; omega)).trans ((keep3 j hj (by simp; omega)).trans
      ((h2.keep j hj (by simp; omega)).trans (b.regs j hj (by simp; omega))))))

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
