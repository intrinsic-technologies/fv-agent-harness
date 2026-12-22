import Harness.Proofs.VmMunmapFrame
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

theorem anonSub (o : Ordinary r) (h : Reached r k root p)
    (rex modrm : UInt8) (hr : RexWPrefix rex.toBitVec) (hm : modrmMod modrm = 3)
    (part : Slice p [rex,0x29,modrm]) :
    let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    let src := gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)
    Changed r k root (p+3) dst (reg (stage r k) dst - reg (stage r k) src) ∧
      flags (stage r (k+1)) = cmpSpec (reg (stage r k) dst) (reg (stage r k) src) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+3)
    (sub_r64_r64_effect_step p rex modrm hr hm)
    (sub_r64_r64_effect_exact p rex modrm hr hm) h.pc part rfl rfl
  refine ⟨Fetched.change step o e.writes ?_,?_⟩
  · intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg _,.flags,.rip]; simp; exact ne) rfl
  · rw [(Fetched.result step o).next o]; exact exactFlags e.flags

theorem munSelect (o : Ordinary r) (h : Here r k root 0x20ba9a)
    (late : ¬unmapEarly (R r k 6) (R r k 2)) :
    (unmapValid (R r k 6) (R r k 2) ∧ Walk r k (k+8) root 0x20bab9 noWrite ∧
      ∀ j, j ≠ 0 → R r (k+8) j = R r k j) ∨
    (¬unmapValid (R r k 6) (R r k 2) ∧ ∃ l, Walk r k l root 0x20bace noWrite ∧
      ∀ j, j ≠ 0 → R r l j = R r k j) := by
  have a : Put r k root 0x20ba9d 0 (R r k 6) := put h.bank
    (Channel.mov64RRStep o h.dest 0x48 0xf0 (by decide) rfl bytes20ba9a)
  have b : Put r (k+1) root 0x20baa1 0 (R r (k+1) 0 >>> 26) := put a.atEnd.bank
    (Trap.shr64Imm8Step o a.atEnd.dest 0x48 0xe8 26 (by decide) rfl rfl bytes20ba9d).1
  obtain ⟨cmp,hf⟩ := Dispatch.cmp64Imm8Step o b.atEnd.dest 0x48 0xf8 0x40 (by decide) rfl rfl bytes20baa1
  have c : Keep r (k+2) root 0x20baa5 := keep b.atEnd.bank cmp
  change flags _ = cmpSpec (R r (k+2) 0) (64 : Word) at hf
  rw [b.val,a.val] at hf
  have flag : cc (stage r (k+3)) 5 = decide (¬inWindow (R r k 6)) := by
    rw [cc,hf,cmpNe,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    change _ / _ ≠ 64 ↔ _
    unfold inWindow
    omega
  have tr := (a.trail.trans b.trail).trans c.trail
  have regC (j : BitVec 5) (x : j ≠ 0) : R r (k+3) j = R r k j := by
    rw [c.regs,b.other j x,a.other j x]
  by_cases win : inWindow (R r k 6)
  case neg =>
    have d : Keep r (k+3) root 0x20bace := keep c.atEnd.bank
      (cond8 o c.atEnd.dest 5 0x27 true (flag.trans (decide_eq_true win)) bytes20baa5 (by decide))
    exact .inr ⟨fun ok => win ok.2.2.1,_,⟨d.atEnd,tr.trans d.trail⟩,
      fun j x => (d.regs j).trans (regC j x)⟩
  have d : Keep r (k+3) root 0x20baa7 := keep c.atEnd.bank
    (cond8 o c.atEnd.dest 5 0x27 false (flag.trans (decide_eq_false (fun x => x win))) bytes20baa5 (by decide))
  have e : Put r (k+4) root 0x20bab1 0 0x104000000 := put d.atEnd.bank
    (Dispatch.mov64Imm64Step o d.atEnd.dest 0x48 0xb8 (by decide) (by unfold MovImmOpcode; decide)
      0x104000000 bytes20baa7)
  have f : Put r (k+5) root 0x20bab4 0 (R r (k+5) 0 - R r (k+5) 6) := put e.atEnd.bank
    (anonSub o e.atEnd.dest 0x48 0xf0 (by decide) rfl bytes20bab1).1
  obtain ⟨cmp',hc⟩ := Channel.cmp64RRStep o f.atEnd.dest 0x48 0xd0 (by decide) rfl bytes20bab4
  have g : Keep r (k+6) root 0x20bab7 := keep f.atEnd.bank cmp'
  have regF (j : BitVec 5) (x : j ≠ 0) : R r (k+6) j = R r k j := by
    rw [f.other j x,e.other j x,d.regs,regC j x]
  have over : cc (stage r (k+7)) 2 = decide (0x104000000 < (R r k 6).toNat + (R r k 2).toNat) := by
    change flags _ = cmpSpec (R r (k+6) 0) (R r (k+6) 2) at hc
    rw [cc,hc,condHolds_2,Refine.cmpSpec_CF,f.val,e.val,e.other 6 (by decide),d.regs,
      regC 6 (by decide),regF 2 (by decide),Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,
      BitVec.toNat_sub]
    change (2^64 - _ + 0x104000000) % 2^64 < _ ↔ _
    unfold inWindow at win
    omega
  have mid := (((tr.trans d.trail).trans e.trail).trans f.trail).trans g.trail
  by_cases too : 0x104000000 < (R r k 6).toNat + (R r k 2).toNat
  · have u : Keep r (k+7) root 0x20bace := keep g.atEnd.bank
      (cond8 o g.atEnd.dest 2 0x15 true (over.trans (decide_eq_true too)) bytes20bab7 (by decide))
    exact .inr ⟨fun ok => Nat.not_lt_of_ge ok.2.2.2 too,_,⟨u.atEnd,mid.trans u.trail⟩,
      fun j x => (u.regs j).trans ((g.regs j).trans (regF j x))⟩
  have u : Keep r (k+7) root 0x20bab9 := keep g.atEnd.bank
    (cond8 o g.atEnd.dest 2 0x15 false (over.trans (decide_eq_false too)) bytes20bab7 (by decide))
  exact .inl ⟨⟨Classical.byContradiction (fun z => late (.inl z)),fun z => late (.inr z),win,by omega⟩,
    ⟨u.atEnd,mid.trans u.trail⟩,fun j x => (u.regs j).trans ((g.regs j).trans (regF j x))⟩

structure MunReady (r : KernelRun) (k l : Nat) (root p sp ret : Word) : Prop
    extends Walk r k l root p (localStack sp) where
  ptr : R r l 4 = down sp 40
  words : Words (M r l) (down sp 32) (munWords r k ret)
  di : R r l 7 = R r k 7
  si : R r l 6 = R r k 6
  dx : R r l 2 = R r k 2

theorem munEntry (o : Ordinary r) (h : Here r k root 0x201340)
    (ptr : R r k 4 = sp) (room : Room sp 40) (top : Contains (M r k) sp ret)
    (low : ret.toNat < 2^32) (late : ¬unmapEarly (R r k 6) (R r k 2)) :
    (unmapValid (R r k 6) (R r k 2) ∧ MunReady r k (k+23) root 0x20bab9 sp ret) ∨
    (¬unmapValid (R r k 6) (R r k 2) ∧ ∃ l, MunReady r k l root 0x20bace sp ret) := by
  have start := unmapCheck o h (room.weaken (by decide)) ptr top low
  rw [ite_eq_right late] at start
  obtain ⟨a,regs⟩ := start
  have ret' := top.above (Nat.le_refl _) (show Above (M r (k+9)) (M r k) sp from by
    intro x lo hi
    exact a.trail.byte x (.inl hi) (fun e => Nat.not_lt_of_ge lo e.2))
  obtain ⟨b,pos,regs',ws⟩ := munOpen o a.atEnd room ((regs 4 (by decide)).trans ptr) ret'
  unfold munWords at ws
  rw [regs 3 (by decide),regs 14 (by decide),regs 15 (by decide),regs 5 (by decide)] at ws
  have args (j : BitVec 5) (x : j ≠ 0) (y : j ≠ 4) (z : j ≠ 5) : R r (k+15) j = R r k j :=
    (regs' j y z).trans (regs j x)
  have si := args 6 (by decide) (by decide) (by decide)
  have dx := args 2 (by decide) (by decide) (by decide)
  have pass {n : Nat} {q : Word} (c : Walk r (k+15) n root q noWrite)
      (rc : ∀ j, j ≠ 0 → R r n j = R r (k+15) j) :
      MunReady r k n root q sp ret :=
    ⟨⟨c.atEnd,(a.trail.trans b.trail).after c.trail⟩,(rc 4 (by decide)).trans pos,
      ws.above (Above.plain c.trail.below),
      (rc 7 (by decide)).trans (args 7 (by decide) (by decide) (by decide)),
      (rc 6 (by decide)).trans si,(rc 2 (by decide)).trans dx⟩
  have split := munSelect o b.atEnd (by rw [si,dx]; exact late)
  rw [si,dx] at split
  rcases split with ⟨ok,c,rc⟩|⟨bad,l,c,rc⟩
  · exact .inl ⟨ok,pass c rc⟩
  · exact .inr ⟨bad,l,pass c rc⟩

end VmClock
end JobChannel.HTTPS.Agent.Low
