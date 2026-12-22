import Kernel.Proofs.PortCodecCfgSites

namespace Kernel.Proofs.Direct.PortCodec
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot PrepPci
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

theorem ip20b3aa : PrepCert.Site 0x20b3aa (Form.imm32 0xbf 0x3008) :=
  ⟨PrepCert.Form.imm32_ok _ _ (by decide),PrepCert.Form.imm32_local _ _,
    by decide +kernel,by decide,⟨5,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b3af : PrepCert.Site 0x20b3af (Form.xor32 0xf6) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,PrepCert.Form.xor32_local _,
    by decide +kernel,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b3b1 : PrepCert.Site 0x20b3b1 (PrepCert.Form.call 0x32a) :=
  ⟨PrepCert.Form.call_ok _,PrepCert.Form.call_local _,
    by decide +kernel,by decide,⟨5,.push,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b3d2 : PrepCert.Site 0x20b3d2 (Form.move32 0xdf) :=
  ⟨PrepCert.Form.move32_ok _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b3d4 : PrepCert.Site 0x20b3d4 (Form.xor32 0xf6) :=
  ⟨PrepCert.Form.xor32_ok _ rfl,PrepCert.Form.xor32_local _,
    by decide +kernel,by decide,⟨2,.bits 1,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b3d6 : PrepCert.Site 0x20b3d6 (PrepCert.Form.call 0x305) :=
  ⟨PrepCert.Form.call_ok _,PrepCert.Form.call_local _,
    by decide +kernel,by decide,⟨5,.push,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

structure Sibling (j : Nat) (ret : Addr) (x y : View) : Prop where
  di : y.regs[7] = bump (endpoint + j*8)
  si : y.regs[6] = 0
  sp : y.sp = 0x123feb8
  ip : y.pc = 0x20b6e0
  ram : y.ram = memStore x.ram 0x123feb8 ret
  keep : KeepsRegs [4,6,7] x.regs y.regs

variable {w : InitialWorld} {l : Loader} {x : View} {j : Nat} {ret : Addr}

private theorem siblingCall {pc : Addr} {d : BitVec 32}
    (site : PrepCert.Site pc (PrepCert.Form.call d))
    (toCfg : pc + 5 + d.signExtend 64 = 0x20b6e0) (next : pc + 5 = ret)
    (sp : x.sp = 0x123fec0) (back : Low x.ram) (u v f : Addr)
    (di : u = bump (endpoint + j*8)) (si : v = 0) :
    PrepCert.Cert w l 1 ⟨pc,(Vector.set x.regs 7 u).set 6 v,f,x.ram⟩ (Sibling j ret x) := by
  let r := (Vector.set x.regs 7 u).set 6 v
  have sub : r[4] - 8 = 0x123feb8 := by
    change x.regs[4] = 0x123fec0 at sp
    simp [r,sp]
  refine PrepCert.Cert.issue site rfl ⟨?_,?_⟩ (fun _ => ?_)
  · change PrepCert.Store x.ram (r[4]-8) 8
    rw [sub]
    exact cfgSlot back (by decide)
  · change (pc + 5 + d.signExtend 64).toNat < 2^30
    rw [toCfg]
    decide
  · change inText (pc+5+d.signExtend 64) ∧ PrepCert.Permit w l (.store (r[4]-8) (pc+5)) ∧
      PrepCert.Cert w l 0 ⟨pc+5+d.signExtend 64,r.set 4 (r[4]-8),f,
        memStore x.ram (r[4]-8) (pc+5)⟩ (Sibling j ret x)
    rw [toCfg,sub,next]
    refine ⟨by unfold inText; decide,cfgPermit _ (by decide),.done ⟨?_,?_,?_,rfl,rfl,?_⟩⟩
    · simp [r,di]
    · simp [r,si]
    · change (r.set 4 0x123feb8)[4] = _
      simp
    · intro i hi keep
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep
      simp (disch := omega) only [r,Vector.getElem_set_ne]

theorem firstSibling (ip : x.pc = 0x20b3aa) (sp : x.sp = 0x123fec0) (back : Low x.ram) :
    PrepCert.Cert w l 3 x (Sibling 1 0x20b3b6 x) := by
  refine PrepCert.Cert.issue ip20b3aa ip trivial (fun _ => ?_)
  change inText (x.pc+5) ∧ PrepCert.Permit w l .none ∧ PrepCert.Cert w l 2
    ⟨x.pc+5,Vector.set x.regs 7 0x3008,x.flags,x.ram⟩ (Sibling 1 0x20b3b6 x)
  rw [ip]
  refine ⟨by unfold inText; decide,trivial,?_⟩
  refine PrepCert.Cert.issue ip20b3af rfl trivial (fun _ => ⟨?_,trivial,?_⟩)
  · change inText 0x20b3b1
    unfold inText
    decide
  refine siblingCall ip20b3b1 (by decide +kernel) rfl sp back 0x3008 _ _ rfl ?_
  rw [show modrmReg 0xf6 = modrmRm 0xf6 from rfl,Form.xor_self]
  rfl

theorem nextSibling (ip : x.pc = 0x20b3d2) (sp : x.sp = 0x123fec0)
    (bx : x.regs[3] = bump (endpoint + j*8)) (hj : j < 32) (back : Low x.ram) :
    PrepCert.Cert w l 3 x (Sibling j 0x20b3db x) := by
  have di : (x.regs[3].setWidth 32).setWidth 64 = bump (endpoint + j*8) := by
    rw [bx,bump,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
    exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by unfold endpoint; omega)
  refine PrepCert.Cert.issue ip20b3d2 ip trivial (fun _ => ?_)
  change inText (x.pc+2) ∧ PrepCert.Permit w l .none ∧ PrepCert.Cert w l 2
    ⟨x.pc+2,Vector.set x.regs 7 ((x.regs[3].setWidth 32).setWidth 64),x.flags,x.ram⟩
      (Sibling j 0x20b3db x)
  rw [ip]
  refine ⟨by unfold inText; decide,trivial,?_⟩
  refine PrepCert.Cert.issue ip20b3d4 rfl trivial (fun _ => ⟨?_,trivial,?_⟩)
  · change inText 0x20b3d6
    unfold inText
    decide
  refine siblingCall ip20b3d6 (by decide +kernel) rfl sp back _ _ _ di ?_
  rw [show modrmReg 0xf6 = modrmRm 0xf6 from rfl,Form.xor_self]
  rfl

end Kernel.Proofs.Direct.PortCodec
