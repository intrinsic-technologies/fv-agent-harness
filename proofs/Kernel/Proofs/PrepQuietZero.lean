import Kernel.Proofs.PrepQuietZeroCycle

namespace Kernel.Proofs.Direct.PrepQuiet
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 600000

variable {w : InitialWorld} {l : Loader} {pre x y z : View}

namespace Page

theorem restore (c : Called pre x) (en : ZeroPage.Entered x 0x803000 y)
    (run : ZeroPage.Loop 0x803000 y 512 z) (bank : Bank z.ram) :
    PrepCert.Cert w l 2 z (ZeroPage.Post 0x123fee0 0x20ac36 0x803000 x) := by
  have saved : x.regs[4]-8 = 0x123fee0 := by rw [c.sp]; rfl
  have sp : z.regs[4] = 0x123fee0 :=
    (run.regs 4 (by decide) (by decide)).trans (en.stack.trans saved)
  have stack : Inside (ZeroPage.away 0x803000) 0x123fee0 16 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    change 0x123fee0 ≤ p.toNat at lo
    change ¬ (0x803000 ≤ p.toNat ∧ p.toNat < 0x804000)
    omega
  have frame : Inside (ZeroPage.away 0x803000) 0x123fee0 8 :=
    ⟨by decide,by decide,fun p lo hi => stack.2.2 p lo (by omega)⟩
  have eq : y.ram = memStore x.ram 0x123fee0 x.regs[5] := by rw [en.ram,saved]
  have old : memLoad z.ram 0x123fee0 64 = x.regs[5] := by
    rw [run.outside.load frame,eq,word64_at]
  have tail : Inside (ZeroPage.away 0x803000) 0x123fee8 8 := stack.sub 8 8 (by decide)
  have get : memLoad z.ram 0x123fee8 64 = 0x20ac36 := by
    have sep : Separate 0x123fee0 8 0x123fee8 8 := by unfold Separate; decide
    rw [run.outside.load tail,eq,read_past x.ram 0x123fee0 x.regs[5] 0x123fee8 64 sep,c.ram,word64_at]
    rfl
  have top : PrepCert.Read z.ram 0x123fee0 8 :=
    PrepRam.stack_read bank (by decide) (by decide)
  have next : PrepCert.Read z.ram 0x123fee8 8 :=
    PrepRam.stack_read bank (by decide) (by decide)
  have pc : z.pc = 0x206f84 := run.pc
  apply PrepCert.Cert.atPc pc
  prep_step ip206f84
  · rw [sp]; exact top
  refine PrepCert.Cert.retTo ip206f85 0x20ac36 (by unfold inText; decide) rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,sp] using next
  · simpa [View.sp,View.reg,sp] using get
  apply PrepCert.Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,run.filled,?_⟩
  · simp [View.put,View.sp,View.reg,sp]
  · simp [View.put,run.arg]
  · simp [View.put,run.index,bump]
  · intro j hj free
    simp at free
    obtain ⟨na,nc,ns⟩ := free
    by_cases bp : j = 5
    · subst j
      simp [View.put,sp]
      exact old
    · simp [View.put,Ne.symm ns,Ne.symm bp]
      exact (run.regs j hj (by simp [na,nc])).trans
        (en.regs j hj (by simp [na,nc,ns,bp]))
  · obtain ⟨f,hf⟩ := en.flags
    rw [run.exit rfl,hf,Form.overwrite]
  · refine Frame.trans ?_ (run.outside.mono fun _ hp => hp.1)
    rw [eq]
    exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide)
      fun _ hp lo hi => hp.2 ⟨lo,hi⟩

end Page

theorem kzero (pc : x.pc = 0x20ac31) (sp : x.regs[4] = 0x123fef0)
    (arg : x.regs[7] = 0x803000) (bank : Bank x.ram) :
    PrepCert.Cert w l 2061 x (ZeroPost x) := by
  refine (Page.call pc sp arg bank).bind (k := 2060) fun y c => ?_
  have start := c.bank bank
  refine (Page.entry c start).present.bind (k := 2050) fun z cur => ?_
  have full : Bank z.ram := fun p hp => cur.2 p (start p hp)
  refine (Page.clear full cur.1).bind (k := 2) fun _ loop => ?_
  exact (Page.restore c cur.1 loop.1 loop.2).weaken fun _ post => ZeroPost.of_call c post

end Kernel.Proofs.Direct.PrepQuiet
