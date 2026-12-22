import Kernel.Proofs.FamilyVectorsPollExit
import Kernel.Proofs.SlotStackRip

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
stack_read NanoTime.suffix
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s ret : Addr} {x : View}

theorem NanoTime.runK (h : NanoTime.Caller s ret x) :
    SCert 18 x (fun y => ∃ tick, Direct.NanoTime.Post s ret x tick y) := by
  refine (NanoTime.entryK h).bind (m := 15) fun y a => ?_
  apply SCert.atPc a.pc
  refine SCert.issue Clock.ip2074f0 rfl trivial (fun _ => InStack.nil)
    (tame_auto Clock.ip2074f0 bool_true_rfl mxField_rfl) (fun q => ?_)
  exact (Local.Kernel.Proofs.Direct.SlotModel.NanoTime.suffix h.direct a q.tick).weaken
    fun _ post => ⟨_,post⟩

open Direct.NanoTime (CallPost mhz boot) in
theorem NanoTime.invokeK {pc ret s : Addr} {x : View} (site : NanoTime.Invocation pc ret)
    (ip : x.pc = pc) (sp : x.regs[4] = s+24)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+24 ≤ 0x123fff8) (nz : mhz x.ram ≠ 0) :
    SCert 19 x (fun y => ∃ tick, CallPost s ret x tick y) := by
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
  refine Rules.callAt call 0x206d60 ret target after (by decide) ip ?_ ?_ ?_ ?_
  · rw [off]; exact area.sub 16 8 (by decide)
  · rw [off,top]; omega
  · rw [off,top]; omega
  rw [off]
  let callee : View := ⟨0x206d60,x.put 4 (s+16),x.flags,memStore x.ram (s+16) ret⟩
  have pre : NanoTime.Caller s ret callee := by
    refine ⟨rfl,by simp [callee,View.put],lo,hi,low,word64_at _ _ _,?_⟩
    · exact rate.symm ▸ nz
  apply (NanoTime.runK pre).weaken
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

theorem NanoTime.pollCallK {pc ret t : Addr} {x : View} (site : NanoTime.Invocation pc ret)
    (ip : x.pc = pc) (sp : x.regs[4] = t-344) (lo : 0x1220170 ≤ t.toNat)
    (hi : t.toNat ≤ 0x123fff8) (nz : Direct.NanoTime.mhz x.ram ≠ 0) :
    SCert 19 x (fun y => ∃ tick, Direct.NanoTime.CallPost (t-368) ret x tick y) := by
  have lt : (368 : Addr) ≤ t := BitVec.le_def.mpr (by change 368 ≤ t.toNat; omega)
  have d : (t-368).toNat = t.toNat - 368 := BitVec.toNat_sub_of_le lt
  refine NanoTime.invokeK site ip ?_ (by omega) (by omega) nz
  rw [sp,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.StackCopy
open Kernel.Proofs.Direct.Schedule (procAddr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {t ret r : Addr} {x y z : View}

theorem Scanned.timedK (h : Scanned i t ret r x y) (st : Stack t)
    (nz : Direct.NanoTime.mhz x.ram ≠ 0) (time : (timeout x).setWidth 32 ≠ 0) (none : r = 0)
    (next : Decision 0x208875 y z) : SCert 21 z (Waited i t ret r x y) := by
  have := st.lo
  have := st.hi
  apply (NanoTime.pollCallK (t := t) NanoTime.site208875 next.pc (by rw [next.regs,h.sp])
    (by omega) (by omega) (by rw [next.ram,h.toSaved.mhz st]; exact nz)).bind (m := 2)
  rintro u ⟨tick,c⟩
  have p : u.regs[14] = procAddr i := by rw [c.regs 14 (by decide) (by decide),next.regs,h.proc]
  have fr : Frame (offClock t) y.ram u.ram := next.ram ▸ c.frame
  apply (Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.check_clock c.pc p).weaken
  intro v d
  have spill : Frame (offClock t) y.ram v.ram := by rw [d.ram]; exact fr
  refine ⟨h.keep st ?_ spill,⟨tick,?_⟩,spill⟩
  · rw [d.regs,← next.regs]
    exact c.regs
  · rw [d.pc,waitTarget,ite_eq_right time,ite_eq_left none,st.deadline_off i fr,c.ax,
      next.ram,h.toSaved.mhz st,h.toSaved.boot st]
    rfl

theorem Scanned.waitK (h : Scanned i t ret r x y) (st : Stack t)
    (ip : y.pc = 0x20886a) (nz : Direct.NanoTime.mhz x.ram ≠ 0) :
    SCert (waitCost x r) y (Waited i t ret r x y) := by
  have first := Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.check_timeout st ip h.bp h.args
  unfold waitCost
  by_cases zero : (timeout x).setWidth 32 = 0
  · rw [ite_eq_left zero] at first ⊢
    apply first.weaken
    intro z d
    have spill : Frame (offClock t) y.ram z.ram := by rw [d.ram]; exact .refl _
    refine ⟨h.keep st ?_ spill,⟨0,?_⟩,spill⟩
    · rw [d.regs]; exact .refl _ _
    · rw [d.pc,waitTarget,ite_eq_left zero]
  rw [ite_eq_right zero] at first ⊢
  have second : SCert 4 y (Decision (if r = 0 then 0x208875 else 0x20888f) y) := by
    apply first.bind (m := 2)
    intro z d
    apply (Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.check_ready d.pc).weaken
    intro u f
    exact ⟨by rw [f.pc,d.regs,h.ready],f.regs.trans d.regs,f.ram.trans d.ram⟩
  by_cases none : r = 0
  · rw [ite_eq_left none] at second ⊢
    exact second.bind (m := 21) fun _ d => h.timedK st nz zero none d
  · rw [ite_eq_right none] at second ⊢
    apply second.weaken
    intro z d
    have spill : Frame (offClock t) y.ram z.ram := by rw [d.ram]; exact .refl _
    refine ⟨h.keep st ?_ spill,⟨0,?_⟩,spill⟩
    · rw [d.regs]; exact .refl _ _
    · rw [d.pc,waitTarget,ite_eq_right zero,ite_eq_right none]

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
