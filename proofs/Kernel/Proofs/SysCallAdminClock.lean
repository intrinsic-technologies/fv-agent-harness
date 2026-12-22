import Kernel.Proofs.SysCallTxCompleteAvoidClockCall
import Kernel.Proofs.SysCallAdminPollSlotSites
import Kernel.Proofs.AssemblyDriverCheckedAvoid

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin.Clock
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open Kernel.Proofs.Direct.NanoTime (Caller AtRead ReadPost Converted Post CallPost globals nanos boot
  mhz fraction whole scaledRem boot_input mhz_input)
open Kernel.Proofs.Direct.NicAdmin.Probe (Budget)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {K : Addr → Prop} {ret tick : Addr} {x y z t u : View}

theorem avoidScratch (hK : ∀ q, K q → ¬ Window 0x123fde8 0x50 q) (a : Addr)
    (lo : 0x123fde8 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123fe38) (v : Addr) :
    Avoids K (Write.store a v).journal := by
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp k
    exact hK p k (by unfold Window at hp ⊢; omega)

macro "avoid_reg " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine AvoidCert.issue $site ?_ ?_ (fun _ => .nil) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [$facts,*]))

theorem load64RipA {n : Nat} {Q : View → Prop} {pc : Addr} {d : BitVec 32}
    {rex : UInt8} {r : BitVec 3} (site : Kernel.Proofs.Registry.PC.Avoid.OtherSite
      pc (Form.load64 rex r (.rip d))) (a next : Addr)
    (hd : pc+7+d.signExtend 64 = a) (hf : pc+7 = next)
    (ip : x.pc = pc) (safe : Inside Inputs a 8)
    (cont : OtherCert K n
      ⟨next,x.put (Form.operandReg rex r) (memLoad x.ram a 64),x.flags,x.ram⟩ Q) :
    OtherCert K (n+1) x Q := by
  refine .issue site ip ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (x.pc+7+d.signExtend 64) 8
    rw [ip,hd]; exact safe
  · change OtherCert K n ⟨x.pc+7,x.put (Form.operandReg rex r)
        (memLoad x.ram (x.pc+7+d.signExtend 64) 64),x.flags,x.ram⟩ Q
    rw [ip,hd,hf]; exact cont

theorem pushMov (hK : ∀ q, K q → ¬ Window 0x123fde8 0x50 q) (h : Caller 0x123fde8 ret x) :
    OtherCert K 2 x (fun u => u.pc = 0x206d64 ∧ u.regs[4] = 0x123fdf0 ∧
      u.regs[5] = 0x123fdf0 ∧ (∀ j (hj : j < 32), j ≠ 4 → j ≠ 5 → u.regs[j] = x.regs[j]) ∧
      u.flags = x.flags ∧ u.ram = memStore x.ram 0x123fdf0 x.regs[5]) := by
  apply AvoidCert.atPc h.pc
  slot_avoid_step (markOther _ _ NanoTime.ip206d60 rfl unchanged rfl) with [h.sp]
  · exact TxComplete.stack8 (by decide) (by decide)
  · exact avoidScratch hK _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ NanoTime.ip206d61 rfl unchanged rfl) with []
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,fun j hj a b => ?_,rfl,by simp⟩
  simp [Ne.symm a,Ne.symm b]

theorem callA (hK : ∀ q, K q → ¬ Window 0x123fde8 0x50 q) {u : View} (ip : u.pc = 0x206d64)
    (sp : u.regs[4] = 0x123fdf0) :
    OtherCert K 1 u (fun v =>
      v = ⟨0x2074f0,u.put 4 (u.sp-8),u.flags,memStore u.ram (u.sp-8) (0x206d69 : Addr)⟩) := by
  have s : u.sp = 0x123fdf0 := sp
  refine AvoidCert.call (markOther _ _ NanoTime.ip206d64 rfl unchanged rfl) 0x2074f0 0x206d69
    (by decide +kernel) (by decide) (by decide) ip ?_ ?_ (.done rfl)
  · rw [s]; exact TxComplete.stack8 (by decide) (by decide)
  · rw [s]; exact avoidScratch hK _ (by decide) (by decide) _

theorem entryA (hK : ∀ q, K q → ¬ Window 0x123fde8 0x50 q) (h : Caller 0x123fde8 ret x) :
    OtherCert K 3 x (AtRead 0x123fde8 x) := by
  refine (pushMov hK h).bind (k := 1) fun u hu => ?_
  obtain ⟨upc,u4,u5,ukeep,uflags,uram⟩ := hu
  refine (callA hK upc u4).weaken fun v hv => ?_
  subst hv
  have s : u.sp = 0x123fdf0 := u4
  have down : (0x123fdf0 : Addr) - 8 = 0x123fde8 := by decide
  refine ⟨rfl,?_,?_,uflags,?_⟩
  · simp [View.put,s]
  · intro j hj keep
    simp at keep
    simp [View.put,Ne.symm keep.1]
    exact ukeep j hj keep.1 keep.2
  · simp only [s,down,uram,Direct.NanoTime.saved]
    rfl

theorem readReturnA {s : Addr} (sp : x.regs[4] = s)
    (stack : Inside Inputs s 8) (target : ret.toNat < 2^30)
    (fetch : memLoad x.ram s 64 = ret) (tick : Addr) :
    OtherCert K 3 ⟨0x2074f2,ClockRead.stamp x.regs tick,x.flags,x.ram⟩
      (ReadPost s ret x tick) := by
  refine AvoidCert.issue (markOther _ _ Clock.ip2074f2 rfl unchanged rfl) rfl trivial (fun _ => .nil)
    (fun _ => ?_)
  direct_wide
  refine AvoidCert.issue (markOther _ _ Clock.ip2074f6 rfl unchanged rfl) rfl trivial (fun _ => .nil)
    (fun _ => ?_)
  direct_wide
  refine AvoidCert.retTo (markOther _ _ Clock.ip2074f9 rfl unchanged rfl) ret target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,ClockRead.stamp,sp] using stack
  · simpa [View.sp,View.reg,ClockRead.stamp,sp] using fetch
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,⟨_,rfl⟩,rfl⟩
  · simp [View.put,View.sp,View.reg,ClockRead.stamp,sp]
  · simp [View.put,ClockRead.stamp,Clock.shift_value,shiftCount,Clock.or_value,Clock.combine]
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c⟩ := keep
    simp [View.put,ClockRead.stamp,Ne.symm a,Ne.symm b,Ne.symm c]

theorem convertA (ip : x.pc = 0x206d69) {start d : Addr}
    (ax : x.regs[0] = tick) (first : boot x.ram = start) (freq : mhz x.ram = d)
    (nz : d ≠ 0) :
    OtherCert K 8 x (Converted 0x206d69 x (tick-start) d) := by
  have sites := NanoTime.standalone
  unfold boot at first
  unfold mhz at freq
  apply AvoidCert.atPc ip
  refine AvoidCert.issue (markOther _ _ sites.sub rfl unchanged rfl) rfl ?_ (fun _ => .nil) (fun _ => ?_)
  · change Inside Inputs (0x206d69+7+(0x422bf8 : BitVec 32).signExtend 64) 8
    rw [sites.subTarget]
    exact boot_input
  change OtherCert K 7 ⟨0x206d69+7,Vector.set x.regs (gprIndex 0)
      (x.regs[0] - memLoad x.ram (0x206d69+7+(0x422bf8 : BitVec 32).signExtend 64) 64),
    (subSpec x.regs[0] (memLoad x.ram (0x206d69+7+(0x422bf8 : BitVec 32).signExtend 64) 64)).2.store x.flags,
    x.ram⟩ _
  rw [sites.subTarget,first,ax]
  refine load64RipA (markOther _ _ sites.load rfl unchanged rfl) 0x20d200 (0x206d69+14) sites.loadTarget
    (BitVec.add_assoc 0x206d69 7 7) rfl mhz_input ?_
  rw [freq]
  avoid_reg (markOther _ _ sites.clear₁ rfl unchanged rfl) with [Form.xor32,BitVec.add_assoc]
  avoid_reg (markOther _ _ sites.div₁ rfl unchanged rfl) with
    [Form.div64,Form.div64_quot,Form.div64_rem,BitVec.add_assoc]
  · exact Form.div64_zero_high _ _ nz
  avoid_reg (markOther _ _ sites.mul₁ rfl unchanged rfl) with
    [Form.imul64Imm32,Form.mulImm32,Form.imul64_value,BitVec.add_assoc]
  avoid_reg (markOther _ _ sites.mul₂ rfl unchanged rfl) with
    [Form.imul64Imm32,Form.mulImm32,Form.imul64_value,BitVec.add_assoc]
  avoid_reg (markOther _ _ sites.clear₂ rfl unchanged rfl) with [Form.xor32,BitVec.add_assoc]
  avoid_reg (markOther _ _ sites.div₂ rfl unchanged rfl) with
    [Form.div64,Form.div64_quot,Form.div64_rem,BitVec.add_assoc]
  · exact Form.div64_zero_high _ _ nz
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,⟨_,rfl⟩,rfl⟩
  · simp [fraction,scaledRem]
  · simp
  · simp [scaledRem]
  · simp [whole]
  · intro j hj free
    simp at free
    obtain ⟨a0,a1,a2,a6⟩ := free
    simp [Ne.symm a0,Ne.symm a1,Ne.symm a2,Ne.symm a6]

theorem restoreA (h : Caller 0x123fde8 ret x) (a : AtRead 0x123fde8 x y)
    (r : ReadPost 0x123fde8 0x206d69 y tick z)
    (c : Converted 0x206d69 z (tick - boot x.ram) (mhz x.ram) t) :
    OtherCert K 3 t (Post 0x123fde8 ret x tick) := by
  have ram : t.ram = Direct.NanoTime.saved 0x123fde8 x := c.ram.trans (r.ram.trans a.ram)
  have bp : memLoad t.ram (0x123fde8+8) 64 = x.regs[5] := by
    rw [ram,Direct.NanoTime.saved,read_past _ _ _ _ _ ?_,word64_at]
    unfold Separate
    simp only [BitVec.reduceToNat,BitVec.reduceAdd]
    omega
  have get : memLoad t.ram (0x123fde8+16) 64 = ret := by
    rw [ram,Direct.NanoTime.saved,read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_,h.fetch] <;>
      unfold Separate <;> simp only [BitVec.reduceToNat,BitVec.reduceAdd] <;> omega
  have top : Inside Inputs (0x123fde8+8) 8 := (h.stack.sub 8 8 (by decide)).mono fun _ => .inl
  have next : Inside Inputs (0x123fde8+16) 8 := (h.stack.sub 16 8 (by decide)).mono fun _ => .inl
  have sp : t.regs[4] = 0x123fde8+8 := (c.regs 4 (by decide) (by decide)).trans r.sp
  obtain ⟨f,hf⟩ := c.flags
  obtain ⟨g,hg⟩ := r.flags
  apply AvoidCert.atPc c.pc
  avoid_reg (markOther _ _ NanoTime.ip206d8f rfl unchanged rfl) with [c.ax,c.si,hf,hg,a.flags]
  refine AvoidCert.issue (markOther _ _ NanoTime.ip206d92 rfl unchanged rfl) rfl ?_ (fun _ => .nil)
    (fun _ => ?_)
  all_goals try direct_normalize
  · rw [sp]; exact top
  refine AvoidCert.retTo (markOther _ _ NanoTime.ip206d93 rfl unchanged rfl) ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,sp,BitVec.add_assoc] using next
  · simpa [View.sp,View.reg,sp,BitVec.add_assoc] using get
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [View.put,View.sp,View.reg,sp]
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
  · rw [ram]; exact Direct.NanoTime.frame h

theorem runA (hK : ∀ q, K q → ¬ Window 0x123fde8 0x50 q) (h : Caller 0x123fde8 ret x) :
    OtherCert K 18 x (fun y => ∃ tick, Post 0x123fde8 ret x tick y) := by
  refine (entryA hK h).bind (k := 15) fun y a => ?_
  apply AvoidCert.atPc a.pc
  refine AvoidCert.issue (markOther _ _ Clock.ip2074f0 rfl unchanged rfl) rfl trivial (fun _ => .nil)
    (fun q => ?_)
  have low : Inside Inputs 0x123fde8 8 := h.low.mono fun _ => .inl
  have fetch : memLoad y.ram 0x123fde8 64 = 0x206d69#64 := by rw [a.ram,Direct.NanoTime.saved,word64_at]
  refine (readReturnA a.sp low (by decide) fetch q.tick).bind (k := 11) fun z r => ?_
  have ram := r.ram.trans a.ram
  have start : boot z.ram = boot x.ram := ram.symm ▸ (globals h).1
  have freq : mhz z.ram = mhz x.ram := ram.symm ▸ (globals h).2
  refine (convertA r.pc r.ax start freq h.nonzero).bind (k := 3) fun t c => ?_
  exact (restoreA h a r c).weaken fun _ post => ⟨_,post⟩

theorem invokeA {pc ret : Addr} (hK : ∀ q, K q → ¬ Window 0x123fde8 0x50 q)
    (site : NanoTime.Invocation pc ret) (okpc : (pc == 0x202310) = false)
    (other : (pc == 0x205b90) = false)
    (ip : x.pc = pc) (sp : x.regs[4] = 0x123fe00) (nz : mhz x.ram ≠ 0) :
    OtherCert K 19 x (fun y => ∃ tick, CallPost 0x123fde8 ret x tick y) := by
  obtain ⟨d,call,target,after,low⟩ := site
  have off : x.sp - 8 = (0x123fde8 : Addr)+16 := by
    change x.regs[4] - 8 = _
    rw [sp]
    decide
  have timed : boot (memStore x.ram ((0x123fde8 : Addr)+16) ret) = boot x.ram := by
    apply read_past
    unfold Separate
    simp only [BitVec.reduceToNat,BitVec.reduceAdd]
    omega
  have rate : mhz (memStore x.ram ((0x123fde8 : Addr)+16) ret) = mhz x.ram := by
    apply read_past
    unfold Separate
    simp only [BitVec.reduceToNat,BitVec.reduceAdd]
    omega
  refine AvoidCert.call (Kernel.Proofs.Registry.PC.Avoid.markOther _ _ call okpc unchanged other) 0x206d60 ret target after (by decide) ip ?_ ?_ ?_
  · rw [off]; exact TxComplete.stack8 (by decide) (by decide)
  · rw [off]; exact avoidScratch hK _ (by decide) (by decide) _
  rw [off]
  let callee : View := ⟨0x206d60,x.put 4 ((0x123fde8 : Addr)+16),x.flags,
    memStore x.ram ((0x123fde8 : Addr)+16) ret⟩
  have pre : Caller 0x123fde8 ret callee := by
    refine ⟨rfl,by simp [callee,View.put],⟨by decide,by decide,fun p a b => .inr (.inl ⟨?_,?_⟩)⟩,?_,
      low,word64_at _ _ _,?_⟩
    · simp at a; omega
    · simp at b; omega
    · unfold Separate; simp only [BitVec.reduceToNat]; omega
    · exact rate.symm ▸ nz
  apply (runA hK pre).weaken
  rintro y ⟨tick,h⟩
  have first : boot callee.ram = boot x.ram := timed
  have freq : mhz callee.ram = mhz x.ram := rate
  refine ⟨tick,h.pc,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.sp]; try decide
  · rw [h.ax,first,freq]
  · rw [h.cx,freq]
  · rw [h.dx,first,freq]
  · rw [h.si,first,freq]
  · intro j hj free
    by_cases eq : j = 4
    · subst j
      rw [h.sp,sp]
      decide
    · rw [h.regs j hj (by simp at free; obtain ⟨a,b,c,d⟩ := free; simp [a,b,c,d,eq])]
      simp [callee,View.put,Ne.symm eq]
  · rw [h.flags,first,freq]
  · have e0 : (0x123fde8 : Addr).toNat = 0x123fde8 := rfl
    have e16 : ((0x123fde8 : Addr)+16).toNat = 0x123fdf8 := by decide
    refine Frame.trans ?_ (h.frame.mono ?_)
    · exact Frame.afterWrite _ _ ret (Frame.refl _) (by decide)
        fun _ hp a b => hp ⟨by omega,by omega⟩
    · intro p hp a
      exact hp ⟨a.1,by have := a.2; omega⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin.Clock
