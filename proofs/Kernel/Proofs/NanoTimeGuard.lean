import Kernel.Proofs.NanoTimeGuardRead

namespace Kernel.Proofs.Direct.NanoTime
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open NicExec

namespace Guard

variable {s ret tick : Addr} {x y z t : View}

theorem entry (h : Caller s ret x) (lo : 0x1220000 ≤ s.toNat) : GuardCert 3 x (AtRead s x) := by
  have push : x.regs[4]-8#64 = s+8#64 := by
    rw [h.sp,show s+16 = s+8#64+8#64 from (BitVec.add_assoc s 8 8).symm,BitVec.add_sub_cancel]
  have hi := h.stack.1
  have eight : (s+8#64).toNat = s.toNat+8 := addr_sum s 8 (by omega)
  apply GuardCert.atPc h.pc
  refine GuardCert.issue ip206d60 rfl ?_ (fun _ => ?_) (fun _ => ?_)
  · direct_normalize
    rw [push]; exact h.stack.sub 8 8 (by decide)
  · change SafeJournal (Write.store (x.regs[4]-8#64) x.regs[5]).journal
    rw [push]
    apply SafeJournal.store <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega
  direct_normalize
  refine GuardCert.issue ip206d61 rfl trivial (fun _ => .nil) (fun _ => ?_)
  direct_normalize
  refine GuardCert.call ip206d64 0x2074f0 0x206d69 (by decide +kernel) (by decide)
    (by decide) rfl ?_ ?_ ?_
  · direct_normalize
    simpa [push,BitVec.add_sub_cancel] using h.low
  · have bound (a : Addr) (eq : a = s) : 0x62a9dc ≤ a.toNat := by rw [eq]; omega
    apply bound
    direct_normalize
    rw [push,BitVec.add_sub_cancel]
  direct_normalize
  apply GuardCert.done
  simp [push,BitVec.add_sub_cancel]
  refine ⟨rfl,?_,?_,rfl,rfl⟩
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

theorem restore (h : Caller s ret x) (a : AtRead s x y)
    (r : ReadPost s 0x206d69 y tick z)
    (c : Converted 0x206d69 z (tick - boot x.ram) (mhz x.ram) t) :
    GuardCert 3 t (Post s ret x tick) := by
  have hi := h.stack.1
  have eight : (s+8).toNat = s.toNat + 8 := addr_sum _ 8 (by omega)
  have sixteen : (s+16).toNat = s.toNat + 16 := addr_sum _ 16 (by omega)
  have ram : t.ram = saved s x := c.ram.trans (r.ram.trans a.ram)
  have bp : memLoad t.ram (s+8) 64 = x.regs[5] := by
    rw [ram,saved,read_past _ _ _ _ _ ?_,word64_at]
    unfold Separate
    omega
  have get : memLoad t.ram (s+16) 64 = ret := by
    rw [ram,saved,read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_,h.fetch] <;>
      unfold Separate <;> omega
  have top : Inside Inputs (s+8) 8 := (h.stack.sub 8 8 (by decide)).mono fun _ => .inl
  have next : Inside Inputs (s+16) 8 := (h.stack.sub 16 8 (by decide)).mono fun _ => .inl
  have sp : t.regs[4] = s+8 := (c.regs 4 (by decide) (by decide)).trans r.sp
  obtain ⟨f,hf⟩ := c.flags
  obtain ⟨g,hg⟩ := r.flags
  apply GuardCert.atPc c.pc
  nano_reg ip206d8f with [c.ax,c.si,hf,hg,a.flags]
  refine GuardCert.issue ip206d92 rfl ?_ (fun _ => .nil) (fun _ => ?_)
  all_goals try direct_normalize
  · rw [sp]; exact top
  refine Guard.retTo ip206d93 ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,sp,BitVec.add_assoc] using next
  · simpa [View.sp,View.reg,sp,BitVec.add_assoc] using get
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [View.put,View.sp,View.reg,sp,BitVec.add_assoc]
  · simp [View.put,nanos]
  · simp [View.put,c.cx]
  · simp [View.put,c.dx]
  · simp [View.put,c.si]
  · intro j hj keep
    simp at keep
    obtain ⟨a0,a1,a2,a4,a6⟩ := keep
    by_cases eq : j = 5
    · subst j; simpa [View.put,sp] using bp
    · simp [View.put,Ne.symm a4,Ne.symm eq,Ne.symm a0]
      rw [c.regs j hj (by simp [a0,a1,a2,a6]),r.regs j hj (by simp [a0,a2,a4])]
      exact a.regs j hj (by simp [a4,eq])
  · rfl
  · rw [ram]; exact frame h

theorem suffix (h : Caller s ret x) (a : AtRead s x y) (tick : Addr) :
    GuardCert 14 ⟨0x2074f2,ClockRead.stamp y.regs tick,y.flags,y.ram⟩ (Post s ret x tick) := by
  have low : Inside Inputs s 8 := h.low.mono fun _ => .inl
  have fetch : memLoad y.ram s 64 = 0x206d69#64 := by rw [a.ram,saved,word64_at]
  apply (Guard.readReturn a.sp low (by decide) fetch tick).bind (m := 11)
  intro z r
  have ram := r.ram.trans a.ram
  have start : boot z.ram = boot x.ram := ram.symm ▸ (globals h).1
  have freq : mhz z.ram = mhz x.ram := ram.symm ▸ (globals h).2
  exact (Guard.convert standalone r.pc r.ax start freq h.nonzero).bind fun _ c => Guard.restore h a r c

theorem run (h : Caller s ret x) (lo : 0x1220000 ≤ s.toNat) : GuardCert 18 x (fun y => ∃ tick, Post s ret x tick y) := by
  apply (Guard.entry h lo).bind (m := 15)
  intro y a
  apply GuardCert.atPc a.pc
  refine GuardCert.issue Clock.ip2074f0 rfl trivial (fun _ => .nil) (fun q => ?_)
  exact (Guard.suffix h a q.tick).weaken fun _ post => ⟨_,post⟩

end Guard

theorem guarded {pc ret s : Addr} {x : View} (site : Invocation pc ret)
    (ip : x.pc = pc) (sp : x.regs[4] = s+24)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+24 ≤ 0x123fff8) (nz : mhz x.ram ≠ 0) :
    GuardCert 19 x (fun y => ∃ tick, CallPost s ret x tick y) := by
  obtain ⟨d,call,target,after,low⟩ := site
  have off : x.sp - 8 = s+16 := by
    change x.regs[4] - 8 = _
    rw [sp,show s+24 = s+16+8 from (BitVec.add_assoc s 16 8).symm,BitVec.add_sub_cancel]
  have top : (s+16).toNat = s.toNat + 16 := addr_sum _ 16 (by omega)
  have area : Inside Workspace s 24 :=
    ⟨by omega,by omega,fun p a b => .inr (.inl ⟨by omega,by omega⟩)⟩
  have timed : boot (memStore x.ram (s+16) ret) = boot x.ram := by
    apply read_past
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  have rate : mhz (memStore x.ram (s+16) ret) = mhz x.ram := by
    apply read_past
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  refine GuardCert.call call 0x206d60 ret target after (by decide) ip ?_ ?_ ?_
  · rw [off]; exact area.sub 16 8 (by decide)
  · rw [off,top]; omega
  rw [off]
  let callee : View := ⟨0x206d60,x.put 4 (s+16),x.flags,memStore x.ram (s+16) ret⟩
  have pre : Caller s ret callee := by
    refine ⟨rfl,by simp [callee,View.put],area,?_,low,word64_at _ _ _,?_⟩
    · unfold Separate; simp only [BitVec.reduceToNat]; omega
    · exact rate.symm ▸ nz
  apply (Guard.run pre lo).weaken
  rintro y ⟨tick,h⟩
  have first : boot callee.ram = boot x.ram := timed
  have freq : mhz callee.ram = mhz x.ram := rate
  refine ⟨tick,h.pc,h.sp,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.ax,first,freq]
  · rw [h.cx,freq]
  · rw [h.dx,first,freq]
  · rw [h.si,first,freq]
  · intro j hj free
    by_cases eq : j = 4
    · subst j; exact h.sp.trans sp.symm
    · rw [h.regs j hj (by simp at free; obtain ⟨a,b,c,d⟩ := free; simp [a,b,c,d,eq])]
      simp [callee,View.put,Ne.symm eq]
  · rw [h.flags,first,freq]
  · refine Frame.trans ?_ (h.frame.mono ?_)
    · exact Frame.afterWrite _ (s+16) ret (Frame.refl _) (by omega)
        fun _ hp a b => hp ⟨by omega,by omega⟩
    · intro p hp a
      exact hp ⟨a.1,by have := a.2; omega⟩

end Kernel.Proofs.Direct.NanoTime
