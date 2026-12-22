import Kernel.Proofs.NanoTimeSlotClock

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace NanoTime
open Direct.NanoTime (CallPost mhz boot)
def Invocation (pc ret : Addr) : Prop :=
  ∃ d : BitVec 32, Site pc (Form.call d) ∧ pc+5+d.signExtend 64 = 0x206d60 ∧
    pc+5 = ret ∧ ret.toNat < 2^30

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
    refine ⟨rfl,by simp [callee,View.put],lo,hi,low,word64_at _ _ _,?_⟩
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

end NanoTime

slot_rule NanoTime.site2086ed
slot_rule NanoTime.site208875

end Kernel.Proofs.Direct.SlotModel
