import Kernel.Proofs.PortCodecCfgRegs
import Kernel.Proofs.PrepCertMemory
import Kernel.Proofs.PrepPciStack

namespace Kernel.Proofs.Direct.PortCodec

open X86 X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot PrepPci
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {m : Ram} {a : Addr} {w : InitialWorld} {l : Loader}

theorem cfgSlot (back : Low m) (bounds : 0x123fea8 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x123fef0) :
    PrepCert.Store m a 8 := by
  have inside : Inside (fun p => 0x123fea8 ≤ p.toNat ∧ p.toNat < 0x123fef0) a 8 :=
    ⟨by omega,by omega,fun p lo hi => by omega⟩
  refine ⟨⟨inside.1,⟨by omega,.inr inside.2.1⟩,?_,inside.apart ?_⟩,inside.apart ?_⟩
  · intro i hi
    apply back
    change 0x100000 ≤ (a + BitVec.ofNat 64 i).toNat ∧
      (a + BitVec.ofNat 64 i).toNat < 0x40000000
    have := inside.byte i hi
    omega
  · intro p hs hp
    unfold PrepCert.Scratch at hs
    omega
  · intro p hs hp
    unfold PrepCert.Protected imm inText inRO BootPT.used at hs
    omega

theorem cfgPermit (v : Addr) (bounds : 0x123fea8 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x123fef0) :
    PrepCert.Permit w l (.store a v) := by
  intro p lo hi
  exact .inl (stack_declared w (by omega))

theorem ip20b6e0 : PrepCert.Site 0x20b6e0 (PrepCert.Form.push 0x55) :=
  ⟨PrepCert.Form.push_ok _ (by decide),PrepCert.Form.push_local _,by decide +kernel,
    by decide,⟨1,.push,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b6e1 : PrepCert.Site 0x20b6e1 (Form.move 0x48 0xe5) :=
  ⟨PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,PrepCert.Form.move_local _ _,
    by decide +kernel,by decide,⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b6ef : PrepCert.Site 0x20b6ef (Form.imm32 0xbf 0xcf8) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),PrepCert.Form.imm32_local _ _,
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b6f4 : PrepCert.Site 0x20b6f4 (PrepCert.Form.call 0xffffbddc) :=
  ⟨PrepCert.Form.call_ok _,PrepCert.Form.call_local _,
    by decide +kernel,by decide,⟨5,.push,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip2074d5 : PrepCert.Site 0x2074d5 (Form.move32 0xf0) :=
  ⟨PrepCert.Form.move32_ok _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip2074d7 : PrepCert.Site 0x2074d7 (Form.move32 0xfa) :=
  ⟨PrepCert.Form.move32_ok _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip2074da : PrepCert.Site 0x2074da PrepCert.Form.ret :=
  ⟨PrepCert.Form.ret_ok,PrepCert.Form.ret_local,
    by decide +kernel,by decide,⟨1,.load,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b6f9 : PrepCert.Site 0x20b6f9 (Form.imm32 0xbf 0xcfc) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),PrepCert.Form.imm32_local _ _,
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b6fe : PrepCert.Site 0x20b6fe (PrepCert.Form.pop 0x5d) :=
  ⟨PrepCert.Form.pop_ok _ (by decide),PrepCert.Form.pop_local _,
    by decide +kernel,by decide,⟨1,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip2074e8 : PrepCert.Site 0x2074e8 (Form.move32 0xfa) :=
  ⟨PrepCert.Form.move32_ok _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

end Kernel.Proofs.Direct.PortCodec
