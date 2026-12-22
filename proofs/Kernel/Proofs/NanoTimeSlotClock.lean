import Kernel.Proofs.NanoTimeSlotEntry
import Kernel.Proofs.NanoTimeCall

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule NanoTime.ip206d60
slot_rule NanoTime.ip206d61
slot_rule NanoTime.ip206d64
slot_rule NanoTime.ip206d69
slot_rule NanoTime.ip206d70
slot_rule NanoTime.ip206d77
slot_rule NanoTime.ip206d79
slot_rule NanoTime.ip206d7c
slot_rule NanoTime.ip206d83
slot_rule NanoTime.ip206d8a
slot_rule NanoTime.ip206d8c
slot_rule NanoTime.ip206d8f
slot_rule NanoTime.ip206d92
slot_rule NanoTime.ip206d93
slot_rule NanoTime.standalone

namespace NanoTime
open Direct.NanoTime (ReadPost Caller AtRead Converted Post saved frame globals nanos boot mhz)
variable {s ret tick : Addr} {x y z t : View}
theorem restore (h : Caller s ret x) (a : AtRead s x y)
    (r : ReadPost s 0x206d69 y tick z)
    (c : Converted 0x206d69 z (tick - boot x.ram) (mhz x.ram) t) :
    Cert 3 t (Post s ret x tick) := by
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
  apply Cert.atPc c.pc
  slot_step ip206d8f with [c.ax,c.si,hf,hg,a.flags]
  slot_step ip206d92 with []
  · rw [sp]; exact top
  refine Cert.retTo ip206d93 ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,sp,BitVec.add_assoc] using next
  · simpa [View.sp,View.reg,sp,BitVec.add_assoc] using get
  apply Cert.done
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
    Cert 14 ⟨0x2074f2,ClockRead.stamp y.regs tick,y.flags,y.ram⟩ (Post s ret x tick) := by
  have low : Inside Inputs s 8 := h.low.mono fun _ => .inl
  have fetch : memLoad y.ram s 64 = 0x206d69#64 := by rw [a.ram,saved,word64_at]
  apply (readReturn a.sp low (by decide) fetch tick).bind (m := 11)
  intro z r
  have ram := r.ram.trans a.ram
  have start : boot z.ram = boot x.ram := ram.symm ▸ (globals h).1
  have freq : mhz z.ram = mhz x.ram := ram.symm ▸ (globals h).2
  exact (convert standalone r.pc r.ax start freq h.nonzero).bind fun _ c => restore h a r c

end NanoTime

namespace NanoTime

structure Caller (s ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x206d60
  sp : x.regs[4] = s+16
  lo : 0x1220000 ≤ s.toNat
  hi : s.toNat+24 ≤ 0x123fff8
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (s+16) 64 = ret
  nonzero : Direct.NanoTime.mhz x.ram ≠ 0

variable {s ret : Addr} {x : View}

theorem Caller.stack (h : Caller s ret x) : Inside Workspace s 24 := by
  have := h.lo
  have := h.hi
  exact ⟨by omega,by omega,fun _ a b => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Caller.direct (h : Caller s ret x) : Direct.NanoTime.Caller s ret x := by
  have := h.lo
  have := h.hi
  exact ⟨h.pc,h.sp,⟨by omega,by omega,fun _ a b => .inr (.inl ⟨by omega,by omega⟩)⟩,
    by unfold Separate; simp only [BitVec.reduceToNat]; omega,h.target,h.fetch,h.nonzero⟩

end NanoTime

slot_rule NanoTime.Caller.low
slot_rule NanoTime.entry

theorem NanoTime.run {s ret : Addr} {x : View} (h : NanoTime.Caller s ret x) :
    Cert 18 x (fun y => ∃ tick, Direct.NanoTime.Post s ret x tick y) := by
  apply (NanoTime.entry h).bind (m := 15)
  intro y a
  apply Cert.atPc a.pc
  refine Cert.issue Clock.ip2074f0 rfl trivial (fun q => ?_)
  exact (NanoTime.suffix h.direct a q.tick).weaken fun _ post => ⟨_,post⟩

end Kernel.Proofs.Direct.SlotModel
