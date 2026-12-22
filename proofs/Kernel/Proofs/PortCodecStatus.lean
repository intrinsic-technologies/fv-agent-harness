import Kernel.Proofs.PrepCert
import Kernel.Proofs.PrepParamsBranches
import Kernel.Proofs.PrepParamsByteLift
import Kernel.Proofs.PrepCertExtra
import Kernel.Proofs.PrepCopyHigh
import Kernel.Proofs.PrepQuietNear

namespace Kernel.Proofs.Direct.PortCodec
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip20b4da : PrepCert.Site 0x20b4da (Form.compare8 0x49 0xfe 5) :=
  ⟨PrepCert.Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
   PrepCert.Form.compare8_local _ _ _,
   by decide +kernel,by decide,⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b4de : PrepCert.Site 0x20b4de (PrepCert.Form.setByteX 0x41 3 0xc7) :=
  ⟨PrepParams.RegStep.prep (PrepCert.Form.setByteX_raw _ _ _ (by unfold RexPrefix; decide) rfl),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by decide,⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b4e2 : PrepCert.Site 0x20b4e2 (Form.jmp8 3) :=
  ⟨PrepCert.Form.jmp8_ok _,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by decide,⟨2,.pure,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b4e4 : PrepCert.Site 0x20b4e4 (PrepCert.Form.xor32X 0x45 0xff) :=
  ⟨PrepCert.Form.xor32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by decide,⟨3,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

structure MaskFlag (v : BitVec 8) (x y : View) : Prop where
  pc : y.pc = 0x20b4e7
  r15b : y.regs[15].setWidth 8 = v
  keep : KeepsRegs [15] x.regs y.regs
  ram : y.ram = x.ram
  bit : v = 0 ∨ v = 1

variable {w : InitialWorld} {l : Loader} {x : View} {i : Nat}

private theorem maskResult (idx : x.regs[14] = bump i) (hi : i ≤ 5) (flags : Addr) :
    let f := cmpSpec x.regs[14] 5
    let v := setccSpec (condHolds 3 (StatusFlags.ofRFLAGS (f.store x.flags)))
    MaskFlag (if i = 5 then 1 else 0) x
      ⟨0x20b4e7,Vector.set x.regs 15 (mergeGPR 8 v x.regs[15]),flags,x.ram⟩ := by
  dsimp only
  refine ⟨rfl,?_,?_,rfl,by split <;> simp⟩
  · have table : ∀ j : Fin 6, setccSpec (condHolds 3 (cmpSpec (bump j.val) 5)) =
        if j.val = 5 then 1 else 0 := by decide +kernel
    simp only [Vector.getElem_set_self,PrepParams.low_byte,StatusFlags.ofRFLAGS_store,idx]
    exact table ⟨i,Nat.lt_succ_of_le hi⟩
  · intro j hj keep
    simp at keep
    simp (disch := omega) only [Vector.getElem_set_ne]

theorem maskFlag (ip : x.pc = 0x20b4da) (idx : x.regs[14] = bump i) (hi : i ≤ 5) :
    PrepCert.Cert w l 3 x (MaskFlag (if i = 5 then 1 else 0) x) := by
  apply PrepCert.Cert.atPc ip
  refine PrepCert.Cert.issue ip20b4da rfl trivial fun _ => ⟨?_,trivial,?_⟩
  · change inText 0x20b4de
    unfold inText
    decide
  refine PrepCert.Cert.issue ip20b4de rfl trivial fun _ => ⟨?_,trivial,?_⟩
  · change inText 0x20b4e2
    unfold inText
    decide
  refine PrepCert.Cert.jmp8 ip20b4e2 0x20b4e7 (by decide +kernel)
    (by unfold inText; decide) rfl (.done ?_)
  exact maskResult idx hi _

private theorem zeroResult (x : View) (flags : Addr) :
    let v := x.regs[15].setWidth 32
    MaskFlag 0 x ⟨0x20b4e7,Vector.set x.regs 15 ((v ^^^ v).setWidth 64),flags,x.ram⟩ := by
  dsimp only
  refine ⟨rfl,by simp,?_,rfl,.inl rfl⟩
  intro j hj keep
  simp at keep
  simp (disch := omega) only [Vector.getElem_set_ne]

theorem maskZero (ip : x.pc = 0x20b4e4) :
    PrepCert.Cert w l 1 x (MaskFlag 0 x) := by
  apply PrepCert.Cert.atPc ip
  refine PrepCert.Cert.issue ip20b4e4 rfl trivial fun _ => ⟨?_,trivial,.done (zeroResult x _)⟩
  change inText 0x20b4e7
  unfold inText
  decide

theorem ip20b577 : PrepCert.Site 0x20b577 (Form.compare8 0x49 0xfc 5) :=
  ⟨PrepCert.Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
   PrepCert.Form.compare8_local _ _ _,
   by decide +kernel,by decide,⟨4,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b57b : PrepCert.Site 0x20b57b (PrepCert.Form.setByte 3 0xc1) :=
  ⟨PrepParams.RegStep.prep (PrepCert.Form.setByte_raw _ _ rfl (by decide)),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by decide,⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b57e : PrepCert.Site 0x20b57e (PrepCert.Form.andBytesX 0x41 0xcf) :=
  ⟨PrepParams.RegStep.prep (PrepCert.Form.andBytesX_raw _ _ (by unfold RexPrefix; decide) rfl),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by decide,⟨3,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b581 : PrepCert.Site 0x20b581 (PrepCert.Form.cmpByteX 0x41 0xff 1) :=
  ⟨PrepParams.RegStep.prep (PrepCert.Form.cmpByteX_raw _ _ _ (by unfold RexPrefix; decide) rfl rfl),
   PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by decide,⟨4,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b585 : PrepCert.Site 0x20b585 (PrepCert.Form.jccNear 5 0x142) :=
  ⟨PrepCert.Form.jccNear_ok _ _,PrepCert.Form.jccNear_local _ _,
   by decide +kernel,by decide,⟨6,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,
   by prep_upper,by prep_df⟩

structure RestoreFlag (v : BitVec 8) (x y : View) : Prop where
  pc : y.pc = if v = 1 then 0x20b58b else 0x20b6cd
  keep : KeepsRegs [1,15] x.regs y.regs
  ram : y.ram = x.ram

private def restored (x : View) : Regs :=
  let f := cmpSpec x.regs[12] 5
  let c := setccSpec (condHolds 3 (StatusFlags.ofRFLAGS (f.store x.flags)))
  let r := Vector.set x.regs 1 (mergeGPR 8 c x.regs[1])
  r.set 15 (mergeGPR 8 (r[15].setWidth 8 &&& r[1].setWidth 8) r[15])

variable {v : BitVec 8}

private theorem restoreResult (idx : x.regs[12] = 5) (good : x.regs[15].setWidth 8 = v)
    (bit : v = 0 ∨ v = 1) (before flags : Addr) :
    let r := restored x
    let f := cmpSpec (r[15].setWidth 8) 1
    RestoreFlag v x
      ⟨if condHolds 5 (StatusFlags.ofRFLAGS (f.store before)) then 0x20b6cd else 0x20b58b,
        r,flags,x.ram⟩ := by
  dsimp only
  refine ⟨?_,?_,rfl⟩
  · have eq : (restored x)[15].setWidth 8 = v &&& 1 := by
      simp (disch := decide) only [restored,Vector.getElem_set_self,Vector.getElem_set_ne,
        PrepParams.low_byte,StatusFlags.ofRFLAGS_store,good,idx]
      rfl
    rw [StatusFlags.ofRFLAGS_store,eq]
    rcases bit with rfl | rfl <;> rfl
  · intro j hj keep
    simp at keep
    simp (disch := omega) only [restored,Vector.getElem_set_ne]

theorem restoreFlag (ip : x.pc = 0x20b577) (idx : x.regs[12] = 5)
    (good : x.regs[15].setWidth 8 = v) (bit : v = 0 ∨ v = 1) :
    PrepCert.Cert w l 5 x (RestoreFlag v x) := by
  apply PrepCert.Cert.atPc ip
  refine PrepCert.Cert.issue ip20b577 rfl trivial fun _ => ⟨?_,trivial,?_⟩
  · change inText 0x20b57b
    unfold inText
    decide
  refine PrepCert.Cert.issue ip20b57b rfl trivial fun _ => ⟨?_,trivial,?_⟩
  · change inText 0x20b57e
    unfold inText
    decide
  refine PrepCert.Cert.issue ip20b57e rfl trivial fun _ => ⟨?_,trivial,?_⟩
  · change inText 0x20b581
    unfold inText
    decide
  refine PrepCert.Cert.issue ip20b581 rfl trivial fun _ => ⟨?_,trivial,?_⟩
  · change inText 0x20b585
    unfold inText
    decide
  refine PrepCert.Cert.jccNear ip20b585 0x20b6cd 0x20b58b (by decide +kernel) rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done ?_)
  exact restoreResult idx good bit _ _

end Kernel.Proofs.Direct.PortCodec
