import Kernel.Proofs.PrepMemorySaved
import Kernel.Proofs.PrepQuietFill
import Kernel.Proofs.PrepCopyGuards

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y : View} {m r : Ram}
variable {pc dst d ret : Addr} {n : Nat} {disp : BitVec 32}

structure ClearTarget (w : InitialWorld) (l : Loader) (m : Ram) (dst d : Addr) (n : Nat) : Prop where
  area : (dst = d ∧ PrepCert.Store m d n) ∨ (BusMemory.High dst d n ∧ Backed m ⟨d,n⟩)
  permit : ∀ p, Window d.toNat n p → LoaderSpan.Allowed w l p 0
  split : Separate 0x123fee0 16 d n

theorem ClearTarget.gap (bank : Bank m) (lo : 0x20d210 ≤ d.toNat)
    (hi : d.toNat+n ≤ 0x1200000) : ClearTarget w l m d d n := by
  refine ⟨.inl ⟨rfl,bank_read bank (by omega) (by omega) (.inl (by omega)),
    by omega,?_⟩,?_,?_⟩
  · intro p hp
    unfold PrepCert.Protected imm inText inRO BootPT.used at hp
    omega
  · intro p hp
    unfold Window at hp
    exact .inl (low_declared _ (by unfold low; omega))
  · exact ⟨by decide,by omega,.inr (Nat.le_trans hi (by decide))⟩

theorem ClearTarget.source (bank : Bank m) (lo : 0x100000 ≤ d.toNat)
    (safe : SafeSpan ⟨d,n⟩)
    (src : ∀ p, Window d.toNat n p → ScrubSourceByte w l p) :
    ClearTarget w l m d d n := by
  have bound : d.toNat+n ≤ 0x40000000 := LoaderSpan.safe_bound safe
  have sep := (LoaderSpan.safe_disjoint safe).2.1
  change 0x1600000 ≤ d.toNat ∨ d.toNat+n ≤ 0x1200000 at sep
  refine ⟨.inl ⟨rfl,PrepRam.span_store safe (PrepRam.low_backed bank lo bound)⟩,
    fun p hp => .inr ⟨src p hp,rfl⟩,by decide,by omega,?_⟩
  change 0x123fee0 + 16 ≤ d.toNat ∨ d.toNat+n ≤ 0x123fee0
  omega

theorem ClearTarget.pool (t : PrepRam.PoolTarget m dst d n) : ClearTarget w l m dst d n := by
  have sep := t.separate 0x123fee0 16 (by decide)
  exact ⟨.inr ⟨t.path,t.backed⟩,fun p hp => .inl (t.declared w p hp),
    sep.2.1,sep.1,sep.2.2.symm⟩

structure ClearArgs (pc dst : Addr) (n : Nat) (x : View) : Prop where
  ip : x.pc = pc
  sp : x.regs[4] = 0x123fef0
  arg : x.regs[7] = dst
  zero : x.regs[6] = 0
  len : x.regs[2] = bump n

abbrev invoked (x : View) (ret : Addr) := PrepCopy.pushed x 0x206ef0 ret

theorem ClearArgs.zeroed (h : ClearArgs pc dst n x) (ret : Addr) :
    Fill.value (invoked x ret) = 0 := by
  have eq : (invoked x ret).regs[6] = 0 := by simpa [invoked,PrepCopy.pushed,View.put] using h.zero
  rw [Fill.value,eq]
  rfl

theorem ClearArgs.caller (h : ClearArgs pc dst n x) (bank : Bank x.ram)
    (target : ClearTarget w l x.ram dst d n) (text : inText ret) :
    PrepQuiet.Clear.Caller w l 0x123fee0 ret dst d n (invoked x ret) := by
  have grow (p : Addr) (hp : (peek x.ram p).isSome) :
      (peek (invoked x ret).ram p).isSome := memStore_isSome _ _ _ _ hp
  have bank' : Bank (invoked x ret).ram := fun p hp => grow p (bank p hp)
  refine ⟨rfl,?_,?_,?_,?_,?_,PrepRam.stack_store bank' (by decide) (by decide),
    by decide,fun _ => target.split,text,word64_at x.ram 0x123fee8 ret⟩
  · simp [invoked,PrepCopy.pushed,View.put]
  · simpa [invoked,PrepCopy.pushed,View.put] using h.arg
  · simpa [invoked,PrepCopy.pushed,View.put] using h.len
  · intro nonempty
    rcases target.area with ⟨eq,store⟩ | ⟨path,back⟩
    · left
      refine ⟨eq,?_⟩
      simpa [bump] using PrepCopy.storePart store grow 0 n (by omega) (by omega)
    · exact .inr ⟨path,fun p hp => grow p (back p hp)⟩
  · intro p hp
    rw [h.zeroed]
    exact target.permit p hp

structure Cleared (ret d : Addr) (n : Nat) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = 0x123fef0
  regs : KeepsRegs [0,1] x.regs y.regs
  image : Frame (fun p => ¬ Window 0x123fee0 16 p) (ramWriteZeros x.ram d n) y.ram
  bank : Bank y.ram

theorem Cleared.saved (h : Cleared ret d n x y) (s : Saved w e m x.ram)
    (hi : d.toNat+n ≤ 0x1200000) : Saved w e (ramWriteZeros m d n) y.ram :=
  s.erase h.image h.bank hi

theorem ClearArgs.after (h : ClearArgs pc dst n x) (bank : Bank x.ram)
    (target : ClearTarget w l x.ram dst d n)
    (done : PrepQuiet.Clear.Post 0x123fee0 ret dst d n (invoked x ret) y) :
    Cleared ret d n x y := by
  refine ⟨done.pc,done.sp,?_,done.after_call (h.zeroed ret) target.split.2.1 ?_ rfl,?_⟩
  · intro j hj keep
    by_cases eq : j = 4
    · subst j
      exact done.sp.trans h.sp.symm
    · refine (done.regs j hj (by simp at keep; simp [keep,eq])).trans ?_
      simp [invoked,PrepCopy.pushed,View.put,Ne.symm eq]
  · refine ⟨by decide,?_⟩
    intro p hp
    change p.toNat < 0x123fee0 ∨ 0x123fee0+16 ≤ p.toNat
    unfold Window at hp
    omega
  · exact fun p hp => done.grows p (memStore_isSome x.ram 0x123fee8 ret p (bank p hp))

structure ClearSite (pc ret : Addr) (disp : BitVec 32) : Prop where
  site : PrepCert.Site pc (PrepCert.Form.call disp)
  jump : pc+5+disp.signExtend 64 = 0x206ef0
  resume : pc+5 = ret
  text : inText ret

theorem ClearArgs.run (h : ClearArgs pc dst n x) (site : ClearSite pc ret disp)
    (bank : Bank x.ram) (target : ClearTarget w l x.ram dst d n) :
    PrepCert.Cert w l (Fill.cost n+1) x (Cleared ret d n x) := by
  have addr : x.sp - 8 = 0x123fee8 := congrArg (fun sp : Addr => sp-8) h.sp
  refine PrepCert.Cert.call site.site 0x206ef0 ret site.jump site.resume
    (by unfold inText; decide) h.ip ?_ ?_ ?_
  · rw [addr]
    exact PrepRam.stack_store bank (by decide) (by decide)
  · rw [addr]
    exact PrepRam.stack_permit _ (by decide) (by decide)
  · rw [addr]
    exact (PrepQuiet.Clear.run (h.caller bank target site.text)).weaken fun _ done =>
      h.after bank target done

theorem ip20ac19 : ClearSite 0x20ac19 0x20ac1e 0xffffc2d2 :=
  ⟨⟨PrepCert.Form.call_ok _,PrepCert.Form.call_local _,by decide +kernel,by decide,
    ⟨5,.push,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩,
    by decide +kernel,by decide,by unfold inText; decide⟩

theorem ip20ac27 : ClearSite 0x20ac27 0x20ac2c 0xffffc2c4 :=
  ⟨⟨PrepCert.Form.call_ok _,PrepCert.Form.call_local _,by decide +kernel,by decide,
    ⟨5,.push,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩,
    by decide +kernel,by decide,by unfold inText; decide⟩

theorem ip20acb7 : ClearSite 0x20acb7 0x20acbc 0xffffc234 :=
  ⟨⟨PrepCert.Form.call_ok _,PrepCert.Form.call_local _,by decide +kernel,by decide,
    ⟨5,.push,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩,
    by decide +kernel,by decide,by unfold inText; decide⟩

theorem ip20acc8 : ClearSite 0x20acc8 0x20accd 0xffffc223 :=
  ⟨⟨PrepCert.Form.call_ok _,PrepCert.Form.call_local _,by decide +kernel,by decide,
    ⟨5,.push,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩,
    by decide +kernel,by decide,by unfold inText; decide⟩

theorem ip20ace0 : ClearSite 0x20ace0 0x20ace5 0xffffc20b :=
  ⟨⟨PrepCert.Form.call_ok _,PrepCert.Form.call_local _,by decide +kernel,by decide,
    ⟨5,.push,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩,
    by decide +kernel,by decide,by unfold inText; decide⟩

theorem ip20acf4 : ClearSite 0x20acf4 0x20acf9 0xffffc1f7 :=
  ⟨⟨PrepCert.Form.call_ok _,PrepCert.Form.call_local _,by decide +kernel,by decide,
    ⟨5,.push,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩,
    by decide +kernel,by decide,by unfold inText; decide⟩

theorem ip20ad0d : ClearSite 0x20ad0d 0x20ad12 0xffffc1de :=
  ⟨⟨PrepCert.Form.call_ok _,PrepCert.Form.call_local _,by decide +kernel,by decide,
    ⟨5,.push,fun _ => true,rfl⟩,by prep_upper,by prep_df⟩,
    by decide +kernel,by decide,by unfold inText; decide⟩

end Kernel.Proofs.Direct.PrepMemory
