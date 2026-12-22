import Kernel.Proofs.PrepPciWrite

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem imm20b458 : Immediate 0x20b458 0xbb 0x80300010 := by decide +kernel

theorem sel20b45d : SelectBX 0x20b45d :=
  ⟨by decide +kernel,
    ⟨PrepCert.Form.move32_ok _ rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
      by decide +kernel,by decide,⟨2,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩,
    by decide +kernel⟩

theorem imm20b469 : Immediate 0x20b469 0xbf 0xcfc := by decide +kernel
theorem imm20b46e : Immediate 0x20b46e 0xbe 0xffffffff := by decide +kernel
theorem call20b473 : CallCode 0x20b473 0x2074d5 := by decide +kernel

theorem ip20b478 : PrepCert.Site 0x20b478 (PrepMap.add32Imm8 0xc3 4) :=
  ⟨PrepMap.add32Imm8_prep _ _ rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b47b : PrepCert.Site 0x20b47b (PrepMap.cmpImm32 0xfb 0x80300028) :=
  ⟨PrepMap.cmpImm32_prep _ _ rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨6,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20b481 : PrepCert.Site 0x20b481 (Form.jcc 5 0xda) :=
  ⟨PrepCert.Form.jcc_ok _ _,PrepCert.Form.jcc_local _ _,by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 5 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

variable {g : Setup} {x : View} {a : UInt32} {w : InitialWorld} {l : Loader} {i : Nat}

def AtProbe (i : Nat) (x : View) : Prop := x.regs[3] = (barAddr i).toBitVec.setWidth 64

theorem probe_test (hi : i < 6) :
    condHolds 5 (cmpSpec (barAddr (i+1)).toBitVec 0x80300028) = true ↔ i+1 < 6 := by
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem probe_tail (ip : x.pc = 0x20b478) (sp : x.sp = 0x123fec0) (hi : i < 6)
    (bx : AtProbe i x) :
    PrepCert.Cert w l 3 x (fun y => (y.pc = if i+1 < 6 then 0x20b45d else 0x20b483) ∧
      y.sp = 0x123fec0 ∧ AtProbe (i+1) y ∧ y.ram = x.ram) := by
  apply PrepCert.Cert.atPc ip
  refine PrepCert.Cert.issue ip20b478 rfl trivial fun _ => ⟨by change inText 0x20b47b; unfold inText; decide,trivial,?_⟩
  let f := (addSpec (x.regs[3].setWidth 32) 4).2.store x.flags
  change PrepCert.Cert w l 2 ⟨0x20b47b,Vector.set x.regs 3
    ((x.regs[3].setWidth 32 + 4#32).setWidth 64),f,x.ram⟩ _
  unfold AtProbe at bx
  rw [bx,low_eax,bar_next]
  let r := Vector.set x.regs 3 ((barAddr (i+1)).toBitVec.setWidth 64)
  have ebx : r[3].setWidth 32 = (barAddr (i+1)).toBitVec := by simp [r]
  refine PrepCert.Cert.issue ip20b47b rfl trivial fun _ => ⟨by change inText 0x20b481; unfold inText; decide,trivial,?_⟩
  change PrepCert.Cert w l 1 ⟨0x20b481,r,(cmpSpec (r[3].setWidth 32) 0x80300028).store f,x.ram⟩ _
  rw [ebx]
  refine PrepCert.Cert.jcc ip20b481 0x20b45d 0x20b483 rfl rfl
    (by unfold inText; decide) (by unfold inText; decide) rfl (.done ⟨?_,?_,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store,probe_test hi]
  · change r[4] = _
    simpa [r] using (show x.regs[4] = _ from sp)
  · change r[3] = _
    simp [r]

variable [Kernel.Proofs.NetworkConfig]

theorem probe_step (g : Setup) : WritesBar g 0x20b45d 0x20b483 AtProbe resetBars g.h.barMasks := by
  intro i x a hi ip sp back bx
  refine Block.bind (sel20b45d.run (g := g) (a := a) (bars := updating resetBars g.h.barMasks i)
    (i := i) ip sp back bx hi) ?_
  rintro y q ⟨addr,rfl⟩
  refine Block.bind (write_immediate (port := 0xcfc) (v := 0xffffffff) (g := g)
    imm20b469 imm20b46e call20b473 addr.ip addr.sp addr.kept.back (probe g.contract hi)) ?_
  rintro z r ⟨value,rfl⟩
  have kept := addr.kept.trans value.kept
  refine Block.cert (probe_tail value.ip value.sp hi ((addr.keep.trans value.keep 3 (by decide)
    (by decide)).trans bx)) ?_
  rintro t ⟨pc,stack,idx,mem⟩
  exact Block.done ⟨pc,stack,idx,by rw [mem]; exact kept,rfl⟩

theorem probe_run (ip : x.pc = 0x20b458) (sp : x.sp = 0x123fec0) (back : Low x.ram) :
    Block g x (query a) (Wrote 0x20b483 AtProbe x.ram g.h.barMasks) := by
  let y : View := ⟨0x20b45d,Vector.set x.regs 3 0x80300010,x.flags,x.ram⟩
  have init : PrepCert.Cert g.w g.l 1 x (fun z => z = y) :=
    imm20b458.cert (by decide) ip (.done rfl)
  refine Block.exactView init ?_
  refine (probe_step g).all (x := y) (a := a) rfl g.contract rfl ?_ back ?_
  · change y.regs[4] = _
    simpa [y] using (show x.regs[4] = _ from sp)
  · change y.regs[3] = 0x80300010
    simp [y]

end Kernel.Proofs.Direct.PrepPci
