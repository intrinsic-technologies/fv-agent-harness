import Kernel.Proofs.PrepPciBlock
import Kernel.Proofs.PrepPciCall
import Kernel.Proofs.PrepPciForms
import Kernel.Proofs.PrepPciCompare
import Kernel.Proofs.PrepParamsByteLift

namespace Kernel.Proofs.Direct.PrepPci
open X86 X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace PaQuery

theorem ip208acf : PrepCert.Site 0x208acf (cmpEax 0x80000008) :=
  ⟨cmpEax_prep _, PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by decide, ⟨5,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip208ad4 : PrepCert.Site 0x208ad4 (Form.jcc 2 12) :=
  ⟨PrepCert.Form.jcc_ok _ _,PrepCert.Form.jcc_local _ _,by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

theorem ip208add : PrepCert.Site 0x208add (PrepCert.Form.extendByte 0xc0) :=
  ⟨PrepParams.RegStep.prep (PrepCert.Form.extendByte_raw _ rfl (by decide)),
    PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.pure,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip208ae0 : PrepCert.Site 0x208ae0 (PrepCert.Form.pop 0x5b) :=
  ⟨PrepCert.Form.pop_ok _ (by decide),PrepCert.Form.pop_local _,by decide +kernel,by decide,
    ⟨1,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip208ae1 : PrepCert.Site 0x208ae1 PrepCert.Form.ret :=
  ⟨PrepCert.Form.ret_ok,PrepCert.Form.ret_local,by decide +kernel,by decide,
    ⟨1,.load,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae36 : PrepCert.Site 0x20ae36 (Form.cmp32 0xf8 46) :=
  ⟨PrepCert.Form.cmp32_ok _ _ rfl rfl,PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by decide,⟨3,.bits 0,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae39 : PrepCert.Site 0x20ae39 (Form.jcc 2 0x13) :=
  ⟨PrepCert.Form.jcc_ok _ _,PrepCert.Form.jcc_local _ _,by decide +kernel,by decide,
    ⟨2,.pure,fun f => condHolds 2 (StatusFlags.ofRFLAGS f),rfl⟩,by prep_upper,by prep_df⟩

variable {w : InitialWorld} {l : Loader} {x : View} {r : Cpuid.Registers}

def middle (x : View) (r : Cpuid.Registers) : View :=
  ⟨0x208adb,Vector.set (answerRegs x.regs r) 0 0x80000008,
    (cmpSpec r.1 0x80000008).store x.flags,x.ram⟩

theorem mid (x : View) (ok : Valid .top r) :
    PrepCert.Cert w l 3 (after .top x r) (fun y => y = middle x r) := by
  refine PrepCert.Cert.issue ip208acf rfl trivial fun _ => ⟨?_,trivial,?_⟩
  · change inText 0x208ad4
    unfold inText; decide
  · have eax : (answerRegs x.regs r)[0].setWidth 32 = r.1 := by
      simp [answerRegs]
    change PrepCert.Cert w l 2 ⟨0x208ad4,answerRegs x.regs r,
      (cmpSpec ((answerRegs x.regs r)[0].setWidth 32) 0x80000008).store x.flags,x.ram⟩ _
    rw [eax]
    refine PrepCert.Cert.jcc ip208ad4 0x208ae2 0x208ad6 rfl rfl
      (by unfold inText; decide) (by unfold inText; decide) rfl ?_
    simp only [StatusFlags.ofRFLAGS_store,top_comparison ok,Bool.false_eq_true,↓reduceIte]
    exact leaf_bits.cert (n := 0) (by decide) rfl (.done rfl)

structure Returned (bp : Addr) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x20ae3b
  sp : y.sp = 0x123fef0
  bpEq : y.regs[5] = bp
  ram : y.ram = m

private theorem leave {rs : Regs} (ip : x.pc = 0x208ae0) (sp : x.sp = 0x123fee0)
    (back : Low x.ram) (save : WidthSaved rs x.ram)
    (eax : x.regs[0].setWidth 32 = (r.1.extractLsb' 0 8).setWidth 32) (ok : Valid .width r) :
    PrepCert.Cert w l 4 x (Returned x.regs[5] x.ram) := by
  refine PrepCert.Cert.issue ip208ae0 ip ?_ fun _ => ⟨?_,trivial,?_⟩
  · change PrepCert.Read x.ram x.sp 8
    rw [sp]
    exact PrepRam.stack_read back (by decide) (by decide)
  · change inText (x.pc + 1)
    rw [ip]
    unfold inText; decide
  · change PrepCert.Cert w l 3 ⟨x.pc+1,Vector.set (x.put 4 (x.sp+8)) 3
      (memLoad x.ram x.sp 64),x.flags,x.ram⟩ _
    rw [sp,ip,save.bx]
    let z := Vector.set (Vector.set x.regs 4 (0x123fee8#64)) 3 rs[3]
    have st : z[4] = 0x123fee8 := by simp [z]
    refine PrepCert.Cert.retTo ip208ae1 0x20ae36 (by unfold inText; decide) rfl ?_ ?_ ?_
    · change PrepCert.Read x.ram z[4] 8
      rw [st]
      exact PrepRam.stack_read back (by decide) (by decide)
    · change memLoad x.ram z[4] 64 = _
      rw [st,save.ret]
    · change PrepCert.Cert w l 2 ⟨0x20ae36,Vector.set z 4 (z[4]+8),x.flags,x.ram⟩ _
      rw [st]
      let u := Vector.set z 4 (0x123fef0#64)
      have a : u[0].setWidth 32 = (r.1.extractLsb' 0 8).setWidth 32 := by simpa [u,z] using eax
      refine PrepCert.Cert.issue ip20ae36 rfl trivial fun _ => ⟨?_,trivial,?_⟩
      · change inText 0x20ae39
        unfold inText; decide
      · change PrepCert.Cert w l 1 ⟨0x20ae39,u,(cmpSpec (u[0].setWidth 32) 46).store x.flags,x.ram⟩ _
        rw [a]
        refine PrepCert.Cert.jcc ip20ae39 0x20ae4e 0x20ae3b rfl rfl
          (by unfold inText; decide) (by unfold inText; decide) rfl (.done ?_)
        refine ⟨?_,?_,?_,rfl⟩
        · simp only [StatusFlags.ofRFLAGS_store,width_comparison ok,Bool.false_eq_true,↓reduceIte]
        · change u[4] = _
          simp [u]
        · change u[5] = _
          simp [u,z]

theorem finish {rs : Regs} (ok : Valid .width r) (sp : x.sp = 0x123fee0)
    (back : Low x.ram) (save : WidthSaved rs x.ram) :
    PrepCert.Cert w l 5 (after .width x r) (Returned x.regs[5] x.ram) := by
  refine PrepCert.Cert.issue ip208add rfl trivial fun _ => ⟨?_,trivial,?_⟩
  · change inText 0x208ae0
    unfold inText; decide
  · let vals := answerRegs x.regs r
    let byte := (vals[0].setWidth 8).setWidth 32
    let y : View := ⟨0x208ae0, Vector.set vals 0 (byte.setWidth 64),x.flags,x.ram⟩
    change PrepCert.Cert w l 4 y _
    have sp' : y.sp = 0x123fee0 := by
      change y.regs[4] = _
      simpa [y,vals,answerRegs] using (show x.regs[4] = _ from sp)
    have eax : y.regs[0].setWidth 32 = (r.1.extractLsb' 0 8).setWidth 32 := by
      simp [y,byte,vals,answerRegs]
      generalize r.fst = v
      bv_kernel
    have bp : y.regs[5] = x.regs[5] := by simp [y,vals,answerRegs]
    rw [← bp]
    exact leave (x := y) rfl sp' back save eax ok

variable [Kernel.Proofs.NetworkConfig]

theorem run {g : Setup} {p : Pci} (ip : x.pc = 0x20ae31) (sp : x.sp = 0x123fef0)
    (back : Low x.ram) :
    Block g x p (fun y t => Returned x.regs[5] (widthStack x.ram x.regs) y ∧ t = p) := by
  refine Block.exactView (start_width ip sp back) ?_
  refine Block.cpuid .top rfl ?_ fun top ok => ?_
  · change (paStart x).regs[0].setWidth 32 = 0x80000000
    simp [paStart]
  refine Block.exactView (mid _ ok) ?_
  refine Block.cpuid .width rfl ?_ fun bits hv => ?_
  · change (middle (paStart x) top).regs[0].setWidth 32 = 0x80000008
    simp [middle]
  have st : (middle (paStart x) top).sp = 0x123fee0 := by
    change (middle (paStart x) top).regs[4] = _
    simp [middle,paStart,answerRegs]
  have bp : (middle (paStart x) top).regs[5] = x.regs[5] := by
    simp [middle,paStart,answerRegs]
    change (Vector.set x.regs 4 (0x123fee8#64))[5] = _
    simp
  refine Block.cert (g := g) (finish hv st (width_kept back x.regs).back (width_saved x.ram x.regs)) ?_
  intro y out
  rw [bp] at out
  exact Block.done ⟨out,rfl⟩

end PaQuery
end Kernel.Proofs.Direct.PrepPci
