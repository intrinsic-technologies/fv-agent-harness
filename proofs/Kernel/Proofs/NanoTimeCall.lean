import Kernel.Proofs.NanoTime

namespace Kernel.Proofs.Direct.NanoTime
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def Invocation (pc ret : Addr) : Prop :=
  ∃ d : BitVec 32, Site pc (Form.call d) ∧ pc+5+d.signExtend 64 = 0x206d60 ∧
    pc+5 = ret ∧ ret.toNat < 2^30

structure CallPost (s ret : Addr) (x : View) (tick : Addr) (y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+24
  ax : y.regs[0] = nanos (tick - boot x.ram) (mhz x.ram)
  cx : y.regs[1] = mhz x.ram
  dx : y.regs[2] = scaledRem (tick - boot x.ram) (mhz x.ram) % mhz x.ram
  si : y.regs[6] = whole (tick - boot x.ram) (mhz x.ram)
  regs : KeepsRegs [0,1,2,6] x.regs y.regs
  flags : y.flags = (addSpec (fraction (tick - boot x.ram) (mhz x.ram))
    (whole (tick - boot x.ram) (mhz x.ram))).2.store x.flags
  frame : Frame (fun p => ¬ Window s.toNat 24 p) x.ram y.ram

theorem invoke {pc ret s : Addr} {x : View} (site : Invocation pc ret)
    (ip : x.pc = pc) (sp : x.regs[4] = s+24)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+24 ≤ 0x123fff8) (nz : mhz x.ram ≠ 0) :
    Cert 19 x (fun y => ∃ tick, CallPost s ret x tick y) := by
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
  refine Cert.call call 0x206d60 ret target after (by decide) ip ?_ ?_
  · rw [off]; exact area.sub 16 8 (by decide)
  rw [off]
  let callee : View := ⟨0x206d60,x.put 4 (s+16),x.flags,memStore x.ram (s+16) ret⟩
  have pre : Caller s ret callee := by
    refine ⟨rfl,by simp [callee,View.put],area,?_,low,word64_at _ _ _,?_⟩
    · unfold Separate; simp only [BitVec.reduceToNat]; omega
    · exact rate.symm ▸ nz
  apply (run pre).weaken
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

theorem site2086ed : Invocation 0x2086ed 0x2086f2 :=
  ⟨0xffffe66e,⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩,
    by decide +kernel,by decide,by decide⟩

theorem site208875 : Invocation 0x208875 0x20887a :=
  ⟨0xffffe4e6,⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩,
    by decide +kernel,by decide,by decide⟩

theorem site208d04 : Invocation 0x208d04 0x208d09 :=
  ⟨0xffffe057,⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩,
    by decide +kernel,by decide,by decide⟩

theorem site208d1e : Invocation 0x208d1e 0x208d23 :=
  ⟨0xffffe03d,⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩,
    by decide +kernel,by decide,by decide⟩

theorem site2091d0 : Invocation 0x2091d0 0x2091d5 :=
  ⟨0xffffdb8b,⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩,
    by decide +kernel,by decide,by decide⟩

theorem site20928d : Invocation 0x20928d 0x209292 :=
  ⟨0xffffdace,⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩,
    by decide +kernel,by decide,by decide⟩

theorem site209c4a : Invocation 0x209c4a 0x209c4f :=
  ⟨0xffffd111,⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩,
    by decide +kernel,by decide,by decide⟩

theorem site209c96 : Invocation 0x209c96 0x209c9b :=
  ⟨0xffffd0c5,⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩,
    by decide +kernel,by decide,by decide⟩

theorem site209cad : Invocation 0x209cad 0x209cb2 :=
  ⟨0xffffd0ae,⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩,
    by decide +kernel,by decide,by decide⟩

theorem site209e16 : Invocation 0x209e16 0x209e1b :=
  ⟨0xffffcf45,⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩,
    by decide +kernel,by decide,by decide⟩

theorem site209e5c : Invocation 0x209e5c 0x209e61 :=
  ⟨0xffffceff,⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩,
    by decide +kernel,by decide,by decide⟩

end Kernel.Proofs.Direct.NanoTime
