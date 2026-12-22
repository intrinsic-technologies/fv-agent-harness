import Kernel.Proofs.NanoTimeRead
import Kernel.Proofs.NanoTimeConvert

namespace Kernel.Proofs.Direct.NanoTime
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Caller (s ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x206d60
  sp : x.regs[4] = s+16
  stack : Inside Workspace s 24
  apart : Separate s 16 0x629968 8
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (s+16) 64 = ret
  nonzero : mhz x.ram ≠ 0

def saved (s : Addr) (x : View) :=
  memStore (memStore x.ram (s+8) x.regs[5]) s 0x206d69#64

def outside (s : Addr) (p : Addr) := ¬ Window s.toNat 16 p

structure AtRead (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x2074f0
  sp : y.regs[4] = s
  regs : KeepsRegs [4,5] x.regs y.regs
  flags : y.flags = x.flags
  ram : y.ram = saved s x

structure Post (s ret : Addr) (x : View) (tick : Addr) (y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+24
  ax : y.regs[0] = nanos (tick - boot x.ram) (mhz x.ram)
  cx : y.regs[1] = mhz x.ram
  dx : y.regs[2] = scaledRem (tick - boot x.ram) (mhz x.ram) % mhz x.ram
  si : y.regs[6] = whole (tick - boot x.ram) (mhz x.ram)
  regs : KeepsRegs [0,1,2,4,6] x.regs y.regs
  flags : y.flags = (addSpec (fraction (tick - boot x.ram) (mhz x.ram))
    (whole (tick - boot x.ram) (mhz x.ram))).2.store x.flags
  frame : Frame (outside s) x.ram y.ram

variable {s ret tick : Addr} {x y z t : View}

theorem Caller.low (h : Caller s ret x) : Inside Workspace s 8 :=
  ⟨by have := h.stack.1; omega,h.stack.2.1,fun p lo hi => h.stack.2.2 p lo (by omega)⟩

theorem entry (h : Caller s ret x) : Cert 3 x (AtRead s x) := by
  have push : x.regs[4]-8#64 = s+8#64 := by
    rw [h.sp,show s+16 = s+8#64+8#64 from (BitVec.add_assoc s 8 8).symm,BitVec.add_sub_cancel]
  apply Cert.atPc h.pc
  direct_step ip206d60
  · rw [push]; exact h.stack.sub 8 8 (by decide)
  direct_step ip206d61
  direct_call ip206d64 to 0x2074f0 return 0x206d69
  · simpa [push,BitVec.add_sub_cancel] using h.low
  apply Cert.done
  simp [push,BitVec.add_sub_cancel]
  refine ⟨rfl,?_,?_,rfl,rfl⟩
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

theorem frame (h : Caller s ret x) : Frame (outside s) x.ram (saved s x) := by
  have hi := h.stack.1
  have add : (s+8).toNat = s.toNat + 8 := addr_sum _ 8 (by omega)
  refine Frame.afterWrite _ s _ ?_ (by omega) fun _ no lo up =>
    no ⟨lo,by omega⟩
  refine Frame.afterWrite _ (s+8) _ (Frame.refl _) (by omega) ?_
  intro p no lo up
  exact no ⟨by omega,by omega⟩

theorem globals (h : Caller s ret x) :
    boot (saved s x) = boot x.ram ∧ mhz (saved s x) = mhz x.ram := by
  have start : Inside (outside s) 0x629968 8 := by
    refine ⟨boot_input.1,boot_input.2.1,?_⟩
    intro p lo hi
    have sep := h.apart.2.2
    unfold outside Window
    omega
  have freq : Inside (outside s) 0x20d200 8 := by
    refine ⟨mhz_input.1,mhz_input.2.1,?_⟩
    intro p lo hi
    unfold outside Window
    change 0x20d200 ≤ p.toNat at lo
    change p.toNat < 0x20d208 at hi
    intro hit
    have ws := h.stack.2.2 p hit.1 (by omega)
    unfold Workspace at ws
    omega
  exact ⟨(frame h).load start,(frame h).load freq⟩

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
  reg_step ip206d8f with [c.ax,c.si,hf,hg,a.flags]
  direct_step ip206d92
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

theorem run (h : Caller s ret x) : Cert 18 x (fun y => ∃ tick, Post s ret x tick y) := by
  apply (entry h).bind (m := 15)
  intro y a
  apply Cert.atPc a.pc
  refine Cert.issue Clock.ip2074f0 rfl trivial (fun q => ?_)
  exact (suffix h a q.tick).weaken fun _ post => ⟨_,post⟩

end Kernel.Proofs.Direct.NanoTime
