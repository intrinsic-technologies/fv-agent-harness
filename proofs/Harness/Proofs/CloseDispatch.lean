import Harness.Proofs.PipeEntryFlow
import Harness.Proofs.CloseFootprint

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open X86Proofs.VM Loop
namespace Dispatch
open Startup Startup.Window Transfer
open Pipes (Over Static Above Area Region Window Frames Waits actor process fd)
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
variable {l u : Nat} {mem mem' : Ram} {sp ret addr asked : Word} {slot : Fin 16}

private theorem condAbove (x y : Word) :
    condHolds 7 (cmpSpec x y) = decide (y.toNat < x.toNat) := by
  rw [condHolds_7, cmpSpec_ZF, Refine.cmpSpec_CF, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne,
    decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro ⟨hnc, hnz⟩
    have hne : x.toNat ≠ y.toNat := fun e => hnz (BitVec.eq_of_toNat_eq e)
    omega
  · intro hlt
    exact ⟨by omega, fun e => by have := congrArg BitVec.toNat e; omega⟩

private theorem condBelowEq (x y : Word) :
    condHolds 6 (cmpSpec x y) = decide (x.toNat ≤ y.toNat) :=
  belowOrEqual x y

open Pipes (sampleAt openAt base)

theorem doSyscallClose {d : Harness.Pipe} {depth : Nat} (o : Ordinary r)
    (a : Entering r k root 0x208280 ret (depth + 1))
    (rdi : reg (stage r k) 7 = process d true)
    (tfNr : Backed (r.state k).cpu.external (tfWord (actor d true) 14) 8 ∧
      memLoad (r.state k).cpu.external (tfWord (actor d true) 14) 64 = 5)
    (tfFd : Backed (r.state k).cpu.external (tfWord (actor d true) 9) 8 ∧
      memLoad (r.state k).cpu.external (tfWord (actor d true) 9) 64 = num (fd d true).val)
    (tfAddr : Backed (r.state k).cpu.external (tfWord (actor d true) 10) 8 ∧
      memLoad (r.state k).cpu.external (tfWord (actor d true) 10) 64 = addr)
    (tfCount : Backed (r.state k).cpu.external (tfWord (actor d true) 11) 8 ∧
      memLoad (r.state k).cpu.external (tfWord (actor d true) 11) 64 = asked) :
    let sp := reg (stage r k) 4
    Entering r (k+21) root 0x202ac0 ret (depth + 1) ∧
    reg (stage r (k+21)) 7 = process d true ∧
    reg (stage r (k+21)) 6 = num (fd d true).val ∧
    reg (stage r (k+21)) 4 = sp ∧
    (∀ j, callee j → reg (stage r (k+21)) j = reg (stage r k) j) ∧
    Flow r k (k+21) (StackPart sp) := by
  let who := actor d true
  let sp := reg (stage r k) 4
  have p1 : Pushed r k root 0x208281 (sp - 8) (reg (stage r k) 5) :=
    push o a.dest rfl a.stack.free.fst 0x55 (by unfold PushOpcode; decide)
      (by constructor; decide; decide; kernel_rfl)
  have st1 : Stack r (k+1) depth [reg (stage r k) 5, ret] := a.stack.push p1
  have fl1 : Flow r k (k+1) (StackPart sp) :=
    Flow.push p1 (by
      have hlo := a.stack.free.fst.lo; have hhi := a.stack.free.fst.hi
      change 0x1200000 ≤ (sp - 8).toNat at hlo
      change (sp - 8).toNat + 8 ≤ 0x1600000 at hhi
      have hsub : (sp - 8 + 8).toNat = (sp - 8).toNat + 8 := by
        rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.sub_add_cancel] at hsub; omega)
  letI := binding r (k+1)
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t2, step2, e2⟩ := plain p1.dest 0x208284
    (mov_r64_r64_effect_step 0x208281 0x48 0xe5 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x208281 0x48 0xe5 (by decide) rfl)
    p1.dest.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  have p2 : Changed r (k+1) root 0x208284 5 (reg (stage r (k+1)) 4) :=
    Fetched.change step2 o e2.writes (fun j ne =>
      e2.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5, .rip]; simp; exact ne) rfl)
  have ov2 : Over r k (k+2) := p1.over.trans (.plain p2.still)
  have keepTf (i : Nat) (hi : i < 22) (u : Nat) (ov : Over r k u)
      (rd : Backed (r.state k).cpu.external (tfWord who i) 8) :
      Backed (r.state u).cpu.external (tfWord who i) 8 ∧
      memLoad (r.state u).cpu.external (tfWord who i) 64 =
        memLoad (r.state k).cpu.external (tfWord who i) 64 := by
    have wb := tfWord_val who hi
    have fb := tfBase_val who
    have sl := who.isLt
    refine ⟨⟨rd.lo, rd.hi, fun j hj => ?_⟩, ?_⟩
    · have ba := Pipes.small_add (a := tfWord who i) (i := j) (by omega)
      rw [ov.frame _ (by omega)]
      exact rd.live j hj
    · apply memLoad_congr; intro j hj
      have ba := Pipes.small_add (a := tfWord who i) (i := j) (by omega)
      simp only [memByte, PhysicalMemory.read]
      rw [ov.frame _ (by omega)]
  have hTfAddr (off : Nat) (idx : Nat) (heq : off = 0x200 + 8 * idx) :
      Roles.procAddr who + BitVec.ofNat 64 off = tfWord who idx := by
    subst heq
    unfold tfWord tfBase num
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have rdi2 : reg (stage r (k+2)) 7 = Roles.procAddr who := by
    rw [p2.other 7 (by decide), p1.regs 7 (by decide)]; exact rdi
  obtain ⟨rdNr, valNr⟩ := keepTf 14 (by decide) (k+2) ov2 tfNr.1
  have p3 := load64Step o p2.dest 0x4c (by decide) 0 (.base 7 (.d32 0x270))
    (by decide) (by decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+2)) 7 + 0x270 = tfWord who 14
        rw [rdi2]; exact hTfAddr 0x270 14 rfl)
    rdNr
  have hr8Load : gprNumber 0 (rexR (UInt8.toBitVec 0x4c)) 0 = 8 := by decide
  have hr8Cmp : gprNumber 0 (rexB (UInt8.toBitVec 0x49)) (modrmRm 0xf8) = 8 := by decide
  have hr6Load : gprNumber 0 (rexR (UInt8.toBitVec 0x48)) 6 = 6 := by decide
  have r8Val : reg (stage r (k+3)) 8 = 5 := by
    rw [←hr8Load, p3.val, valNr, tfNr.2]
  have err : Changed r (k+3) root 0x208292 0 0xffffffffffffffda :=
    Trap.mov64Imm32Step o p3.dest 0x48 0xc0 (by decide) rfl rfl 0xffffffda
      (by constructor; decide; decide; kernel_rfl)
  obtain ⟨p4, fl4⟩ := cmp64Imm8Step o err.dest 0x49 0xf8 0x24 (by decide) (by decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
  have c5 : cc (stage r (k+5)) 6 = true := by
    rw [cc, fl4, hr8Cmp, condBelowEq, err.other 8 (by decide), r8Val]; decide
  have p5 := cond8 o p4.dest 6 0x02 true c5 (by constructor; decide; decide; kernel_rfl) (by decide)
  have h5 : Reached r (k+6) root 0x20829a := Trap.rebase p5.dest (by decide)
  have st25 : Still r (k+2) (k+6) := ((p3.still.trans err.still).trans p4.still).trans p5.still
  have ov5 : Over r k (k+6) := ov2.trans (.plain st25)
  have rdi5 : reg (stage r (k+6)) 7 = Roles.procAddr who := by
    rw [p5.regs 7, p4.regs 7, err.other 7 (by decide), p3.other 7 (by decide), rdi2]
  obtain ⟨rdFd, valFd⟩ := keepTf 9 (by decide) (k+6) ov5 tfFd.1
  have p6 := load64Step o h5 0x48 (by decide) 6 (.base 7 (.d32 0x248))
    (by decide) (by decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+6)) 7 + 0x248 = tfWord who 9
        rw [rdi5]; exact hTfAddr 0x248 9 rfl)
    rdFd
  have ov6 : Over r k (k+7) := ov5.trans (.plain p6.still)
  obtain ⟨rdAd, valAd⟩ := keepTf 10 (by decide) (k+7) ov6 tfAddr.1
  have p7 := load64Step o p6.dest 0x48 (by decide) 2 (.base 7 (.d32 0x250))
    (by decide) (by decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+7)) 7 + 0x250 = tfWord who 10
        rw [p6.other 7 (by decide), rdi5]; exact hTfAddr 0x250 10 rfl)
    rdAd
  have ov7 : Over r k (k+8) := ov6.trans (.plain p7.still)
  obtain ⟨rdCt, valCt⟩ := keepTf 11 (by decide) (k+8) ov7 tfCount.1
  have p8 := load64Step o p7.dest 0x48 (by decide) 1 (.base 7 (.d32 0x258))
    (by decide) (by decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+8)) 7 + 0x258 = tfWord who 11
        rw [p7.other 7 (by decide), p6.other 7 (by decide), rdi5]; exact hTfAddr 0x258 11 rfl)
    rdCt
  have r8_8 : reg (stage r (k+9)) 8 = 5 := by
    rw [p8.other 8 (by decide), p7.other 8 (by decide), p6.other 8 (by decide),
      p5.regs 8, p4.regs 8, err.other 8 (by decide), r8Val]
  obtain ⟨p9, fl9⟩ := cmp64Imm8Step o p8.dest 0x49 0xf8 0x11 (by decide) (by decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
  have c10 : cc (stage r (k+10)) 7 = false := by
    rw [cc, fl9, hr8Cmp, condAbove, r8_8]; decide
  have p10 := cond8 o p9.dest 7 0x25 false c10 (by constructor; decide; decide; kernel_rfl) (by decide)
  have h10 : Reached r (k+11) root 0x2082b5 := Trap.rebase p10.dest (by decide)
  obtain ⟨p11, fl11⟩ := cmp64Imm8Step o h10 0x49 0xf8 0x08 (by decide) (by decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
  have c12 : cc (stage r (k+12)) 7 = false := by
    rw [cc, fl11, hr8Cmp, condAbove, p10.regs 8, p9.regs 8, r8_8]; decide
  have p12 := cond8 o p11.dest 7 0x45 false c12 (by constructor; decide; decide; kernel_rfl) (by decide)
  have h12 : Reached r (k+13) root 0x2082bb := Trap.rebase p12.dest (by decide)
  obtain ⟨p13, fl13⟩ := cmp64Imm8Step o h12 0x49 0xf8 0x03 (by decide) (by decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
  have c14 : cc (stage r (k+14)) 7 = true := by
    rw [cc, fl13, hr8Cmp, condAbove, p12.regs 8, p11.regs 8, p10.regs 8, p9.regs 8, r8_8]; decide
  have p14 := cond8 o p13.dest 7 0x7f true c14 (by constructor; decide; decide; kernel_rfl) (by decide)
  have h14 : Reached r (k+15) root 0x208340 := Trap.rebase p14.dest (by decide)
  obtain ⟨p15, fl15⟩ := cmp64Imm8Step o h14 0x49 0xf8 0x05 (by decide) (by decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
  have c16 : cc (stage r (k+16)) 7 = false := by
    rw [cc, fl15, hr8Cmp, condAbove, p14.regs 8, p13.regs 8, p12.regs 8, p11.regs 8,
      p10.regs 8, p9.regs 8, r8_8]; decide
  have p16 := cond32 o p15.dest 7 0x9e false c16
    (by constructor; decide; decide; kernel_rfl) (by decide)
  have h16 : Reached r (k+17) root 0x20834a := Trap.rebase p16.dest (by decide)
  obtain ⟨p17, fl17⟩ := cmp64Imm8Step o h16 0x49 0xf8 0x04 (by decide) (by decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
  have c18 : cc (stage r (k+18)) 5 = true := by
    rw [cc, fl17, hr8Cmp, p16.regs 8, p15.regs 8, p14.regs 8, p13.regs 8, p12.regs 8,
      p11.regs 8, p10.regs 8, p9.regs 8, r8_8]; decide
  have p18 := cond32 o p17.dest 5 0x10a true c18
    (by constructor; decide; decide; kernel_rfl) (by decide)
  have h18 : Reached r (k+19) root 0x20845e := Trap.rebase p18.dest (by decide)
  have midStill : Still r (k+1) (k+19) :=
    p2.still.trans (st25.trans (((p6.still.trans p7.still).trans p8.still).trans
      ((((p9.still.trans p10.still).trans (p11.still.trans p12.still)).trans
        ((p13.still.trans p14.still).trans (p15.still.trans p16.still))).trans
        (p17.still.trans p18.still))))
  have reg18 (j : BitVec 5) (n5 : j ≠ 5) (n8 : j ≠ 8) (n6 : j ≠ 6) (n2 : j ≠ 2) (n1 : j ≠ 1) (n0 : j ≠ 0) :
      reg (stage r (k+19)) j = reg (stage r (k+1)) j := by
    rw [p18.regs j, p17.regs j, p16.regs j, p15.regs j, p14.regs j, p13.regs j,
      p12.regs j, p11.regs j, p10.regs j, p9.regs j,
      p8.other j n1, p7.other j n2, p6.other j n6,
      p5.regs j, p4.regs j, err.other j n0, p3.other j n8, p2.other j n5]
  have sp18 : reg (stage r (k+19)) 4 = sp - 8 :=
    (reg18 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p1.ptr
  have st18 : Stack r (k+19) depth [reg (stage r k) 5, ret] :=
    st1.still midStill (by rw [sp18, p1.ptr])
  have st18Words : Words (r.state (k+19)).cpu.external (sp - 8) [reg (stage r k) 5, ret] := by
    have := st18.words; rwa [sp18] at this
  have p19 := pop o h18 sp18 st18Words.first 0x5d (by unfold PopOpcode; decide) (by decide)
    (by constructor; decide; decide; kernel_rfl)
  have h19 : Reached r (k+20) root 0x20845f := Trap.rebase p19.dest (by decide)
  have p20 : Retained r (k+20) root 0x202ac0 :=
    jump32 o h19 0xffffa65c (by constructor; decide; decide; kernel_rfl) (by decide)
  have tailStill : Still r (k+1) (k+21) := (midStill.trans p19.still).trans p20.still
  have flAll : Flow r k (k+21) (StackPart sp) := fl1.trans (.plain tailStill)
  have hSp20 : reg (stage r (k+21)) 4 = sp := by
    rw [p20.regs 4, p19.ptr, BitVec.sub_add_cancel]
  have hFree20 : Space (r.state (k+21)).cpu.external sp (depth + 1) := by
    refine ⟨?_, ?_⟩
    · exact (st18Words.first.toCell.transport p19.below).transport p20.still.frame
    · have := st18.free
      rw [sp18] at this
      exact this.move fun _ c => (c.transport p19.below).transport p20.still.frame
  have hRet20 : Contains (r.state (k+21)).cpu.external sp ret := by
    have := ((st18Words.shift p19.below).first).move p20.still.frame
    rwa [BitVec.sub_add_cancel] at this
  refine ⟨⟨p20.dest, ⟨by rw [hSp20]; exact hFree20, by rw [hSp20]; exact ⟨hRet20, True.intro⟩⟩, a.low⟩,
    ?_, ?_, hSp20, ?_, flAll⟩
  · rw [p20.regs 7, p19.regs 7 (by decide) (by decide),
      reg18 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), p1.regs 7 (by decide), rdi]
  · rw [p20.regs 6, p19.regs 6 (by decide) (by decide),
      p18.regs 6, p17.regs 6, p16.regs 6, p15.regs 6, p14.regs 6, p13.regs 6,
      p12.regs 6, p11.regs 6, p10.regs 6, p9.regs 6, p8.other 6 (by decide),
      p7.other 6 (by decide), ←hr6Load, p6.val, valFd, tfFd.2]
  · intro j hj
    by_cases h4 : j = 4
    · subst j; exact hSp20
    by_cases h5 : j = 5
    · subst j
      have h5op : gprNumber 0 0 (opcodeReg 0x5d) = 5 := by decide
      rw [p20.regs 5]; exact (h5op ▸ p19.val)
    have hno : j ≠ 8 ∧ j ≠ 6 ∧ j ≠ 2 ∧ j ≠ 1 := by
      have : ∀ x : BitVec 5, callee x → x ≠ 8 ∧ x ≠ 6 ∧ x ≠ 2 ∧ x ≠ 1 := by decide +kernel
      exact this j hj
    rw [p20.regs j, p19.regs j h5 h4, reg18 j h5 hno.1 hno.2.1 hno.2.2.1 hno.2.2.2 ((by decide +kernel : ∀ i, callee i → i ≠ 0) j hj), p1.regs j h4]

def NoCopyFromUser (r : KernelRun) (i t : Nat) : Prop :=
  ∀ j, i ≤ j → j < t → (stage r j).RIP ≠ 0x205970

private theorem skipCopy (h : Reached r k root p) (off : p ≠ 0x205970)
    (more : NoCopyFromUser r (k+1) u) : NoCopyFromUser r k u := by
  intro j lo hi
  by_cases eq : j = k
  · subst j; letI := binding r k; rw [h.pc]; exact off
  · exact more j (by omega) hi

private theorem prologuePc (o : Ordinary r) (a : Entering r k root 0x202720 ret (12+3))
    (more : NoCopyFromUser r (k+5) u) : NoCopyFromUser r k u := by
  have s0 := a.stack
  have h0 := push o a.dest rfl s0.free.fst 0x55 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have s1 := s0.push h0
  have h1 := writeRbp o h0.dest
  have s2 := s1.still h1.still (h1.other 4 (by decide))
  have h2 := pushHi o h1.dest rfl s2.free.fst 0x56 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have s3 := s2.push h2
  have h3 := push o h2.dest rfl s3.free.fst 0x53 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  exact
    skipCopy a.dest (by decide) <|
    skipCopy h0.dest (by decide) <|
    skipCopy h1.dest (by decide) <|
    skipCopy h2.dest (by decide) <|
    skipCopy h3.dest (by decide) <|
    more

private theorem findPc {d : Harness.Pipe} (o : Ordinary r)
    (h : Reached r k root 0x20272e)
    (wire : Low.Mapped (r.state k).cpu.external d true)
    (proc : reg (stage r k) 7 = process d true) (arg : reg (stage r k) 6 = num (fd d true).val)
    (more : NoCopyFromUser r (k+6) u) : NoCopyFromUser r k u := by
  obtain ⟨a,fl⟩ := compareFd o h (by constructor; decide; decide; kernel_rfl)
  have sm : cc (stage r (k+1)) 7 = false := by
    rw [cc,fl,arg]
    cases d <;> rfl
  have b := cond8 o a.dest 7 0x16 false sm (by constructor; decide; decide; kernel_rfl) (by decide)
  have c := tableLoad o b.dest (by constructor; decide; decide; kernel_rfl) (wire.plain (a.still.trans b.still).frame)
    (by rw [b.regs,a.regs,proc]) (by rw [b.regs,a.regs,arg])
  have f := bias o c.dest (by constructor; decide; decide; kernel_rfl)
  obtain ⟨g,_⟩ := compareIndex o f.dest (by constructor; decide; decide; kernel_rfl)
  exact
    skipCopy h (by decide) <|
    skipCopy a.dest (by decide) <|
    skipCopy b.dest (by decide) <|
    skipCopy c.dest (by decide) <|
    skipCopy f.dest (by decide) <|
    skipCopy g.dest (by decide) <|
    more

private theorem locatePc {d : Harness.Pipe} (o : Ordinary r)
    (s : Found r k l root 0x202756 d true)
    (more : NoCopyFromUser r (l+7) u) : NoCopyFromUser r l u := by
  have a := decIndex o s.dest (by constructor; decide; decide; kernel_rfl)
  have index : reg (stage r (l+1)) 6 = Low.fileIndex d true := by rw [a.val,lo,s.number]; rfl
  have b := triple o a.dest (by constructor; decide; decide; kernel_rfl)
  have c := fileAddress (wr := true) (d := d) o b.dest (by constructor; decide; decide; kernel_rfl) (by rw [b.val,index])
  have f := fdMark o c.dest (by constructor; decide; decide; kernel_rfl)
  have one : reg (stage r (l+4)) 6 = 1 := by
    rw [f.val,c.other 6 (by decide),b.other 6 (by decide),index]
    cases d <;> rfl
  have g := clearResult o f.dest (by constructor; decide; decide; kernel_rfl)
  obtain ⟨i,_⟩ := marked o g.dest (by constructor; decide; decide; kernel_rfl) ((g.other 6 (by decide)).trans one)
  exact
    skipCopy s.dest (by decide) <|
    skipCopy a.dest (by decide) <|
    skipCopy b.dest (by decide) <|
    skipCopy c.dest (by decide) <|
    skipCopy f.dest (by decide) <|
    skipCopy g.dest (by decide) <|
    skipCopy i.dest (by decide) <|
    more

private theorem selectPc {d : Harness.Pipe} (s : Syscall r k root ret d true addr asked)
    (o : Ordinary r) (more : NoCopyFromUser r (k+21) u) : NoCopyFromUser r k u := by
  have a := writeStart (depth := 12) o s.toEntering
  have view := s.wire.over a.over.frame
  have proc := (a.regs 7 (by decide) (by decide) (by decide)).trans s.proc
  have arg := (a.regs 6 (by decide) (by decide) (by decide)).trans s.handle
  have first := find o a.dest view proc arg
  have link := locate o first
  obtain ⟨c,_⟩ := compareSize o link.dest (by constructor; decide; decide; kernel_rfl)
  obtain ⟨m,_⟩ := maxSize o c.dest (by constructor; decide; decide; kernel_rfl)
  exact prologuePc o s.toEntering <| findPc o a.dest view proc arg <| locatePc o first <|
    skipCopy link.dest (by decide) <|
    skipCopy c.dest (by decide) <|
    skipCopy m.dest (by decide) <|
    more

private theorem exitPc {entry : Nat} (o : Ordinary r) (h : Reached r k root 0x2028b9)
    (frame : Returning r entry k true ret) : NoCopyFromUser r k (k+4) := by
  have w0 : Words (r.state k).cpu.external (reg (stage r k) 4) (writeStack r entry ret) := frame.cells
  unfold writeStack at w0
  have h0 : Popped r (k) root 0x2028ba (reg (stage r k) 4) 3 (reg (stage r entry) 3) :=
    pop o h rfl w0.first 0x5b (by unfold PopOpcode; decide) (by decide)
      (by constructor; decide; decide; kernel_rfl)
  have w1 := w0.shift h0.below
  have h1 : Popped r (k+1) root 0x2028bc (reg (stage r k) 4+8) 14 (reg (stage r entry) 14) :=
    popHi o h0.dest h0.ptr w1.first 0x5e (by unfold PopOpcode; decide) (by decide)
      (by constructor; decide; decide; kernel_rfl)
  have w2 := w1.shift h1.below
  have h2 : Popped r (k+2) root 0x2028bd (reg (stage r k) 4+8+8) 5 (reg (stage r entry) 5) :=
    pop o h1.dest h1.ptr w2.first 0x5d (by unfold PopOpcode; decide) (by decide)
      (by constructor; decide; decide; kernel_rfl)
  exact
    skipCopy h (by decide) <|
    skipCopy h0.dest (by decide) <|
    skipCopy h1.dest (by decide) <|
    skipCopy h2.dest (by decide) <|
    fun _ lo hi => by omega

theorem brokenFlow {d : Harness.Pipe} (s : Syscall r k root ret d true addr asked)
    (o : Ordinary r) (peer : (sampleAt r k d).buffer.reader = false) :
    Flow r k (k+37) (StackPart (reg (stage r k) 4)) ∧
    Reached r (k+31) root 0x202849 ∧ Still r (k+5) (k+37) ∧ NoCopyFromUser r k (k+37) := by
  have sel : Selected r k (k+21) root ret d true addr asked := s.select o
  have file : reg (stage r (k+21)) 14 = openAt d true := sel.file
  have a1 := loadField o sel.dest 6 (.base 14 (.d8 4)) (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+21)) 14 + 4 = _; rw [file]) sel.wire.kindBytes
  have v1 : reg (stage r (k+22)) 6 = 4 := a1.val.trans (by rw [sel.wire.kind]; rfl)
  have b1 := writeDefault o a1.dest
  obtain ⟨c1, tc1⟩ := cmpKind o b1.dest 0xfe 1 rfl rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (k+24)) = cmpSpec (lo (stage r (k+23)) 6) 1 at tc1
  have e1 := cond8 o c1.dest 4 0x4f false (by rw [cc, tc1, lo, b1.other 6 (by decide), v1]; rfl)
    (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨f1, tf1⟩ := cmpKind o e1.dest 0xfe 4 rfl rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (k+26)) = cmpSpec (lo (stage r (k+25)) 6) 4 at tf1
  have z1 := cond32 o f1.dest 5 0x11e false
    (by rw [cc, tf1, lo, e1.regs, c1.regs, b1.other 6 (by decide), v1]; rfl)
    (by constructor; decide; decide; kernel_rfl) (by decide)
  have st1 : Still r (k+21) (k+27) :=
    (a1.still.trans (b1.still.trans c1.still)).trans (e1.still.trans (f1.still.trans z1.still))
  have wt : Body r k (k+27) root 0x20279b ret d true addr asked 14 (openAt d true) := sel.writeType o
  have a2 := loadField o wt.dest 0 (.base 14 (.d8 8)) (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+27)) 14 + 8 = _; rw [wt.ref]) wt.wire.linkBytes
  have b2 := writeStride o a2.dest (by constructor; decide; decide; kernel_rfl)
  have off2 : reg (stage r (k+29)) 14 = stride d := by
    have hval : reg (stage r (k+28)) 0 = num (Pipes.index d).val := by
      have := a2.val; rw [wt.wire.channel] at this; exact this
    rw [b2.val, hval]; cases d <;> rfl
  have pr2 := a2.still.trans b2.still
  obtain ⟨c2, fl2⟩ := peerGone o b2.dest (.base 14 (.d32 0x212964)) (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+29)) 14 + 0x212964 = base d + 4; rw [off2]; cases d <;> rfl)
    (wt.wire.plain pr2.frame).peer
  have e2 := cond32 o c2.dest 4 0x95 _ fl2 (by constructor; decide; decide; kernel_rfl) (by decide)
  have st2 : Still r (k+27) (k+31) := pr2.trans (c2.still.trans e2.still)
  have b := s.inspectWrite o
  rw [peer, ite_eq_right (by decide)] at b
  have lost := peerLost o b.dest
  have jmp : Retained r (k+32) root 0x2028b9 :=
    jump8 o lost.dest 0x67 (by constructor; decide; decide; kernel_rfl) (by decide)
  have done := (b.toPath.answerOnly lost jmp).1.stack.write o jmp.dest
  have tail : Still r (k+5) (k+37) :=
    (selectStill s o).trans ((st1.trans st2).trans ((lost.still.trans jmp.still).trans done.steps))
  exact ⟨(writeStartFlow (depth := 12) o s.toEntering).trans (.plain tail), b.dest, tail,
    selectPc s o <|
    skipCopy sel.dest (by decide) <|
    skipCopy a1.dest (by decide) <|
    skipCopy b1.dest (by decide) <|
    skipCopy c1.dest (by decide) <|
    skipCopy e1.dest (by decide) <|
    skipCopy f1.dest (by decide) <|
    skipCopy wt.dest (by decide) <|
    skipCopy a2.dest (by decide) <|
    skipCopy b2.dest (by decide) <|
    skipCopy c2.dest (by decide) <|
    skipCopy b.dest (by decide) <|
    skipCopy lost.dest (by decide) <|
    exitPc o jmp.dest (b.toPath.answerOnly lost jmp).1.stack⟩

end Dispatch
end JobChannel.HTTPS.Agent.Low
