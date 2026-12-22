import Kernel.Proofs.PrepPciEdgeSites
import Kernel.Proofs.PrepPciSurvey

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Fall (pc : Addr) (x y : View) : Prop where
  ip : y.pc = pc
  regs : y.regs = x.regs
  ram : y.ram = x.ram

variable {w : InitialWorld} {l : Loader} {x : View} {g : Setup} {pc : Addr}

theorem original_zero (ip : x.pc = 0x20b40d) (eax : x.regs[0] = 0) :
    PrepCert.Cert w l 2 x (Fall 0x20b415 x) := by
  apply PrepCert.Cert.atPc ip
  refine PrepCert.Cert.issue ip20b40d rfl trivial fun q => ⟨by change inText 0x20b40f; unfold inText; decide,trivial,?_⟩
  change PrepCert.Cert w l 1 ⟨0x20b40f,x.regs,(testSpec (oracleBit q.oracle)
    (x.regs[0].setWidth 32) (x.regs[0].setWidth 32)).store x.flags,x.ram⟩ _
  rw [eax]
  refine PrepCert.Cert.jccNear ip20b40f 0x20b6cd 0x20b415 rfl rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store]
  rfl

theorem original_end (ip : x.pc = 0x20b44c) (idx : x.regs[14] = 5) (sp : x.sp = 0x123fec0) :
    PrepCert.Cert w l 3 x (fun y => y.pc = 0x20b458 ∧ y.sp = 0x123fec0 ∧ y.ram = x.ram) := by
  refine (clear_bx ip20b44c ip (by unfold inText; decide)).bind (k := 2) ?_
  rintro y ⟨pc,regs,mem⟩
  have five : y.regs[14] = 5 := by simp [regs,idx]
  apply PrepCert.Cert.atPc pc
  refine PrepCert.Cert.issue ip20b44e rfl trivial fun _ => ⟨by change inText 0x20b452; unfold inText; decide,trivial,?_⟩
  change PrepCert.Cert w l 1 ⟨0x20b452,y.regs,(cmpSpec y.regs[14] 5).store y.flags,y.ram⟩ _
  rw [five]
  refine PrepCert.Cert.jccNear ip20b452 0x20b6cd 0x20b458 rfl rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨?_,?_,mem⟩)
  · simp only [StatusFlags.ofRFLAGS_store]
    rfl
  · change y.regs[4] = _
    simpa [regs] using (show x.regs[4] = _ from sp)

theorem mask_zero (ip : x.pc = 0x20b49c)
    (eax : x.regs[0] = ((barState 0 g.h.barMasks).read g.h).toBitVec.setWidth 64) :
    PrepCert.Cert w l 2 x (fun y => y.regs = x.regs ∧ y.ram = x.ram ∧
      ((y.pc = 0x20b4a3 ∧ Sized g.h 1) ∨ (y.pc = 0x20b4e4 ∧ ¬ Sized g.h 1))) := by
  apply PrepCert.Cert.atPc ip
  refine PrepCert.Cert.issue ip20b49c rfl trivial fun _ => ⟨by change inText 0x20b4a1; unfold inText; decide,trivial,?_⟩
  change PrepCert.Cert w l 1 ⟨0x20b4a1,x.regs,
    (cmpSpec (x.regs[0].setWidth 32) 0xffffe000).store x.flags,x.ram⟩ _
  rw [eax]
  refine PrepCert.Cert.jcc ip20b4a1 0x20b4e4 0x20b4a3 rfl rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨rfl,rfl,?_⟩)
  simp only [StatusFlags.ofRFLAGS_store]
  cases take : condHolds 5 (cmpSpec ((((barState 0 g.h.barMasks).read g.h).toBitVec.setWidth 64).setWidth 32) 0xffffe000) with
  | false => exact .inl ⟨rfl,first_mask.mp take⟩
  | true => exact .inr ⟨rfl,fun match0 => Bool.noConfusion (take.symm.trans (first_mask.mpr match0))⟩

theorem imm20b533 : Immediate 0x20b533 0xb9 0 := by decide +kernel

theorem restored_zero (ip : x.pc = 0x20b531) (eax : x.regs[0] = 0) (sp : x.sp = 0x123fec0) :
    PrepCert.Cert w l 4 x (fun y => y.pc = 0x20b53c ∧ y.sp = 0x123fec0 ∧
      y.regs[3] = 0 ∧ y.regs[15] = x.regs[15] ∧ y.ram = x.ram) := by
  refine (clear_bx ip20b531 ip (by unfold inText; decide)).bind (k := 3) ?_
  rintro y ⟨pc,regs,mem⟩
  refine imm20b533.cert (by decide) pc ?_
  let r := Vector.set y.regs 1 (0#64)
  have ax : r[0] = 0 := by simp [r,regs,eax]
  refine PrepCert.Cert.issue ip20b538 rfl trivial fun q => ⟨by change inText 0x20b53a; unfold inText; decide,trivial,?_⟩
  change PrepCert.Cert w l 1 ⟨0x20b53a,r,(testSpec (oracleBit q.oracle)
    (r[0].setWidth 32) (r[0].setWidth 32)).store y.flags,y.ram⟩ _
  rw [ax]
  refine PrepCert.Cert.jcc ip20b53a 0x20b57e 0x20b53c rfl rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨?_,?_,?_,?_,mem⟩)
  · simp only [StatusFlags.ofRFLAGS_store]
    rfl
  · change r[4] = _
    simpa [r,regs] using (show x.regs[4] = _ from sp)
  · change r[3] = _
    simp [r,regs]
  · change r[15] = _
    simp [r,regs]

theorem mapped_zero (ip : x.pc = 0x20b5d5) (eax : x.regs[0] = 0xa8000000) :
    PrepCert.Cert w l 2 x (Fall 0x20b5e0 x) := by
  apply PrepCert.Cert.atPc ip
  refine PrepCert.Cert.issue ip20b5d5 rfl trivial fun _ => ⟨by change inText 0x20b5da; unfold inText; decide,trivial,?_⟩
  change PrepCert.Cert w l 1 ⟨0x20b5da,x.regs,
    (cmpSpec (x.regs[0].setWidth 32) 0xa8000000).store x.flags,x.ram⟩ _
  rw [eax]
  refine PrepCert.Cert.jccNear ip20b5da 0x20b699 0x20b5e0 rfl rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store]
  rfl

theorem mapped_end (ip : x.pc = 0x20b617) (idx : x.regs[14] = 5) :
    PrepCert.Cert w l 2 x (Fall 0x20b61d x) := by
  apply PrepCert.Cert.atPc ip
  refine PrepCert.Cert.issue ip20b617 rfl trivial fun _ => ⟨by change inText 0x20b61b; unfold inText; decide,trivial,?_⟩
  change PrepCert.Cert w l 1 ⟨0x20b61b,x.regs,(cmpSpec x.regs[14] 5).store x.flags,x.ram⟩ _
  rw [idx]
  refine PrepCert.Cert.jcc ip20b61b 0x20b699 0x20b61d rfl rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store]
  rfl

theorem clear_index (site : PrepCert.Site pc (PrepCert.Form.xor32X 0x45 0xf6))
    (ip : x.pc = pc) (text : inText (pc+3)) :
    PrepCert.Cert w l 1 x (fun y => y.pc = pc+3 ∧ y.regs = Vector.set x.regs 14 0 ∧ y.ram = x.ram) := by
  apply PrepCert.Cert.atPc ip
  refine PrepCert.Cert.issue site rfl trivial fun _ => ⟨text,trivial,.done ⟨rfl,?_,rfl⟩⟩
  simp only [Effect.apply,PrepCert.Form.xor32X,Form.alu,
    show srcReg 0x45 0xf6 = rmReg 0x45 0xf6 from rfl,Form.xor_self]
  rfl

end Kernel.Proofs.Direct.PrepPci
