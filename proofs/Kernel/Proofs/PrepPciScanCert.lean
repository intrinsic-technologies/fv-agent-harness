import Kernel.Proofs.PrepPciScanSites
import Kernel.Proofs.PrepPciSurvey

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Sibling

variable {w : InitialWorld} {l : Loader} {x : View} {v : UInt32} {i : Nat}

theorem narrow (hi : i < 2^32) :
    ((bump i).setWidth 32).setWidth 64 = bump i := by
  rw [bump,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
  exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) hi

theorem stride (hi : i < 32) :
    (((bump (endpoint+i*8)).setWidth 32) + 8).setWidth 64 = bump (endpoint+(i+1)*8) := by
  rw [bump,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
  change (BitVec.ofNat 32 (endpoint+i*8) + BitVec.ofNat 32 8).setWidth 64 = _
  rw [← BitVec.ofNat_add,BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by unfold endpoint; omega)]
  unfold bump
  congr 1
  omega

theorem last (hi : i ≤ 31) :
    condHolds 4 (cmpSpec ((bump i).setWidth 32) 31) = true ↔ i = 31 := by
  rw [equal_branch,beq_iff_eq,← BitVec.toNat_inj,bump,
    BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64),BitVec.toNat_ofNat]
  change i % 2^32 = 31 ↔ i = 31
  omega

theorem early (hi : i ≤ 31) :
    condHolds 2 (cmpSpec ((bump i).setWidth 32) 31) = true ↔ i < 31 := by
  change decide ((bump i).setWidth 32 < 31) = true ↔ _
  rw [decide_eq_true_eq,BitVec.lt_def,bump,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64),
    BitVec.toNat_ofNat]
  change i % 2^32 < 31 ↔ i < 31
  omega

theorem first (ip : x.pc = 0x20b3b6) (ax : x.regs[0] = v.toBitVec.setWidth 64) :
    PrepCert.Cert w l 2 x (fun y => y.ram = x.ram ∧ y.regs = x.regs ∧
      ((y.pc = 0x20b3c0 ∧ v.toBitVec.extractLsb' 0 16 = 0xffff) ∨
       (y.pc = 0x20b6cd ∧ v.toBitVec.extractLsb' 0 16 ≠ 0xffff))) := by
  apply PrepCert.Cert.atPc ip
  refine PrepCert.Cert.issue ip20b3b6 rfl trivial fun _ => ⟨by change inText 0x20b3ba; unfold inText; decide,trivial,?_⟩
  refine PrepCert.Cert.jccNear ip20b3ba 0x20b6cd 0x20b3c0 rfl rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨rfl,rfl,?_⟩)
  simp only [Effect.apply,cmpAx,Form.flagOp,StatusFlags.ofRFLAGS_store,ax,neq_branch,low_ax]
  change ((if (!(v.toBitVec.extractLsb' 0 16 == 0xffff)) then (0x20b6cd#64) else 0x20b3c0) = _ ∧ _) ∨ _
  by_cases h : v.toBitVec.extractLsb' 0 16 = 0xffff
  · exact .inl ⟨by simp [h],h⟩
  · exact .inr ⟨by simp; exact h,h⟩

theorem start_count : Immediate 0x20b3c0 0xb9 1 := by decide +kernel
theorem start_addr : Immediate 0x20b3c5 0xbb 0x3010 := by decide +kernel

structure Index (i : Nat) (x : View) : Prop where
  ip : x.pc = 0x20b3ca
  sp : x.sp = 0x123fec0
  bx : x.regs[3] = bump (endpoint+(i+1)*8)
  cx : x.regs[1] = bump i

theorem start (ip : x.pc = 0x20b3c0) (sp : x.sp = 0x123fec0) :
    PrepCert.Cert w l 2 x (fun y => Index 1 y ∧ y.ram = x.ram) := by
  refine start_count.cert (by decide) ip ?_
  refine start_addr.cert (by decide) rfl (.done ⟨?_,rfl⟩)
  let r := (Vector.set x.regs 1 (1#64)).set 3 0x3010
  change Index 1 ⟨0x20b3ca,r,x.flags,x.ram⟩
  refine ⟨rfl,?_,?_,?_⟩
  · change r[4] = _
    simpa [r] using (show x.regs[4] = _ from sp)
  · change r[3] = 0x3010
    simp [r]
  · change r[1] = 1
    simp [r]

structure Head (i : Nat) (x y : View) : Prop where
  ip : y.pc = if i = 31 then 0x20b3e8 else 0x20b3d2
  sp : y.sp = 0x123fec0
  idx : y.regs[14] = bump i
  bx : y.regs[3] = bump (endpoint+(i+1)*8)
  ram : y.ram = x.ram

theorem head (h : Index i x) (hi : i ≤ 31) :
    PrepCert.Cert w l 3 x (Head i x) := by
  apply PrepCert.Cert.atPc h.ip
  refine PrepCert.Cert.issue ip20b3ca rfl trivial fun _ => ⟨by change inText 0x20b3cd; unfold inText; decide,trivial,?_⟩
  change PrepCert.Cert w l 2 ⟨0x20b3cd,Vector.set x.regs 14 ((x.regs[1].setWidth 32).setWidth 64),x.flags,x.ram⟩ _
  rw [h.cx,narrow (by omega)]
  let r := Vector.set x.regs 14 (bump i)
  have cx : r[1] = bump i := by simp [r,h.cx]
  refine PrepCert.Cert.issue ip20b3cd rfl trivial fun _ => ⟨by change inText 0x20b3d0; unfold inText; decide,trivial,?_⟩
  change PrepCert.Cert w l 1 ⟨0x20b3d0,r,(cmpSpec (r[1].setWidth 32) 31).store x.flags,x.ram⟩ _
  rw [cx]
  refine PrepCert.Cert.jcc ip20b3d0 0x20b3e8 0x20b3d2 rfl rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨?_,?_,?_,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store,last hi]
  · change r[4] = _
    simpa [r] using (show x.regs[4] = _ from h.sp)
  · change r[14] = _
    simp [r]
  · change r[3] = _
    simp [r,h.bx]

theorem finish (ip : x.pc = 0x20b3e8) (idx : x.regs[14] = bump i) (hi : i ≤ 31)
    (sp : x.sp = 0x123fec0) :
    PrepCert.Cert w l 3 x (fun y => y.ram = x.ram ∧ y.sp = 0x123fec0 ∧ y.regs[3] = 0 ∧
      y.pc = if i < 31 then 0x20b6cd else 0x20b3f4) := by
  refine (clear_bx ip20b3e8 ip (by unfold inText; decide)).bind (k := 2) ?_
  rintro y ⟨pc,regs,mem⟩
  have r14 : y.regs[14] = bump i := by simp [regs,idx]
  apply PrepCert.Cert.atPc pc
  refine PrepCert.Cert.issue ip20b3ea rfl trivial fun _ => ⟨by change inText 0x20b3ee; unfold inText; decide,trivial,?_⟩
  change PrepCert.Cert w l 1 ⟨0x20b3ee,y.regs,(cmpSpec (y.regs[14].setWidth 32) 31).store y.flags,y.ram⟩ _
  rw [r14]
  refine PrepCert.Cert.jccNear ip20b3ee 0x20b6cd 0x20b3f4 rfl rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨mem,?_,?_,?_⟩)
  · change y.regs[4] = _
    simpa [regs] using (show x.regs[4] = _ from sp)
  · change y.regs[3] = _
    simp [regs]
  · simp only [StatusFlags.ofRFLAGS_store,early hi]

end Sibling
end Kernel.Proofs.Direct.PrepPci
