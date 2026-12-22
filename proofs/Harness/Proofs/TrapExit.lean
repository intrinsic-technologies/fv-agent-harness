import Harness.Proofs.SyscallEntry
import Harness.Proofs.TrapIret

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
namespace Trap
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
variable {l u : Nat} {mem mem' : Ram} {sp ret w : Word}

def maskRflags (rf : Word) : Word :=
  (rf &&& (0xffff8cff : BitVec 32).signExtend 64) ||| (0x02 : BitVec 8).signExtend 64

theorem shr47_eq_zero {w : Word} (h : w.toNat < 2^47) : w >>> 47 = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt h

theorem SysretHW.ofFixed (h : SysretHW s) (eq : fixedPart t = fixedPart s) : SysretHW t :=
  ⟨(congrArg (·.IA32_EFER) eq ▸ h.sce),
   (congrArg (·.CR4) eq ▸ h.la57),
   (congrArg (·.CR4) eq ▸ h.cet)⟩

theorem UserLanded.prepend {P : Word → Prop} (fl : Flow r k l P) (u : UserLanded r l n root NoMask) :
    UserLanded r k n root P := by
  refine ⟨Nat.le_trans fl.order u.order, ?_, ?_, ?_, ?_, u.cpl3, u.cr3, u.rip, u.flatCS, u.covered⟩
  · intro j lo hi
    by_cases h : j < l
    · exact fl.quiet j lo h
    · exact u.quiet j (by omega) hi
  · intro j lo hi x xlo nP
    by_cases h : j < l
    · exact fl.tick j lo h x xlo nP
    · exact u.tick j (by omega) hi x xlo id
  · intro x hx nP
    exact (u.frame x hx id).trans (fl.frame x hx nP)
  · intro x hx hlive
    exact u.live x hx (fl.live x hx hlive)

private theorem tfBackedAt (stk : StackBacked mem) (j : Nat) (hj : j < 22) :
    Backed mem (kstackTf + num (8 * j)) 8 := by
  have hbase : kstackTf.toNat = 0x123ff50 := by decide
  have hpos : (kstackTf + num (8 * j)).toNat = 0x123ff50 + 8 * j := by
    unfold num; rw [Pipes.small_add (by omega), hbase]
  exact (stk.cell (by have := stackFloor_max; omega) (by omega)).writable.toBacked

theorem trapExitToSysret (o : Ordinary r) (h : Reached r k root 0x2070b7)
    (rsp : reg (stage r k) 4 = kstackTf) (rax0 : reg (stage r k) 0 = 0) :
    Reached r (k+4) root 0x2070c8 ∧ Still r k (k+4) ∧
    reg (stage r (k+4)) 7 = kstackTf ∧ reg (stage r (k+4)) 4 = kstackTf := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, st0, e0⟩ := plain h 0x2070ba
    (mov_r64_r64_effect_step 0x2070b7 0x48 0xe7 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2070b7 0x48 0xe7 (by decide) rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  have p0 : Changed r k root 0x2070ba 7 (reg (stage r k) 4) :=
    Fetched.change st0 o e0.writes (fun j ne =>
      e0.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7, .rip]; simp; exact ne) rfl)
  obtain ⟨p1, fl1⟩ := test64SelfStep o p0.dest 0x48 0xc0 (by decide) rfl
    (by constructor; decide; decide; kernel_rfl)
  have c2 : cc (stage r (k+2)) 5 = false := by
    have hr0 : gprNumber 0 (rexB (UInt8.toBitVec 0x48)) (modrmRm 0xc0) = 0 := by decide
    have hr0' : gprNumber 0 (rexR (UInt8.toBitVec 0x48)) (modrmReg 0xc0) = 0 := by decide
    rw [fl1, hr0, hr0', p0.other 0 (by decide), rax0]; decide
  have p2 := cond32 o (rebase (q := 0x2070bd) p1.dest (by decide)) 5 0x99 false c2
    (by constructor; decide; decide; kernel_rfl) (by decide)
  have p3 := jump32 o (rebase (q := 0x2070c3) p2.dest (by decide)) 0
    (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨rebase p3.dest (by decide),
    ((p0.still.trans p1.still).trans p2.still).trans p3.still,
    by rw [p3.regs 7, p2.regs 7, p1.regs 7, p0.val, rsp],
    by rw [p3.regs 4, p2.regs 4, p1.regs 4, p0.other 4 (by decide), rsp]⟩

theorem trapExitToIret (o : Ordinary r) (h : Reached r k root 0x2070b7)
    (rsp : reg (stage r k) 4 = kstackTf) (raxNe : reg (stage r k) 0 ≠ 0) :
    Reached r (k+3) root 0x20715c ∧ Still r k (k+3) ∧
    reg (stage r (k+3)) 7 = kstackTf ∧ reg (stage r (k+3)) 4 = kstackTf := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, st0, e0⟩ := plain h 0x2070ba
    (mov_r64_r64_effect_step 0x2070b7 0x48 0xe7 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2070b7 0x48 0xe7 (by decide) rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  have p0 : Changed r k root 0x2070ba 7 (reg (stage r k) 4) :=
    Fetched.change st0 o e0.writes (fun j ne =>
      e0.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7, .rip]; simp; exact ne) rfl)
  obtain ⟨p1, fl1⟩ := test64SelfStep o p0.dest 0x48 0xc0 (by decide) rfl
    (by constructor; decide; decide; kernel_rfl)
  have c2 : cc (stage r (k+2)) 5 = true := by
    have hr0 : gprNumber 0 (rexB (UInt8.toBitVec 0x48)) (modrmRm 0xc0) = 0 := by decide
    have hr0' : gprNumber 0 (rexR (UInt8.toBitVec 0x48)) (modrmReg 0xc0) = 0 := by decide
    have hand : (reg (stage r k) 0 &&& reg (stage r k) 0) = reg (stage r k) 0 := BitVec.and_self
    rw [fl1, hr0, hr0', p0.other 0 (by decide), hand]
    cases h0 : (reg (stage r k) 0 == 0)
    · rfl
    · exact absurd (beq_iff_eq.mp h0) raxNe
  have p2 := cond32 o (rebase (q := 0x2070bd) p1.dest (by decide)) 5 0x99 true c2
    (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨rebase p2.dest (by decide),
    (p0.still.trans p1.still).trans p2.still,
    by rw [p2.regs 7, p1.regs 7, p0.val, rsp],
    by rw [p2.regs 4, p1.regs 4, p0.other 4 (by decide), rsp]⟩

theorem trapExitSysretq (o : Ordinary r) (h : Reached r k root 0x2070b7)
    (rsp : reg (stage r k) 4 = kstackTf) (rax0 : reg (stage r k) 0 = 0)
    (stk : StackBacked (r.state k).cpu.external)
    (hw : SysretHW (stage r k))
    (hCs : memLoad (r.state k).cpu.external (kstackTf + num (8 * 18)) 64 = 0x2b)
    (hSs : memLoad (r.state k).cpu.external (kstackTf + num (8 * 21)) 64 = 0x23)
    (hRip : (memLoad (r.state k).cpu.external (kstackTf + num (8 * 17)) 64).toNat < 2^47) :
    let tf (j : Nat) := memLoad (r.state k).cpu.external (kstackTf + num (8 * j)) 64
    UserLanded r k (k+31) root NoMask ∧
    (stage r (k+31)).RIP = tf 17 ∧
    reg (stage r (k+31)) 4 = tf 20 ∧
    reg (stage r (k+31)) 0 = tf 14 ∧
    reg (stage r (k+31)) 3 = tf 13 ∧
    reg (stage r (k+31)) 1 = tf 17 ∧
    reg (stage r (k+31)) 2 = tf 11 ∧
    reg (stage r (k+31)) 6 = tf 10 ∧
    reg (stage r (k+31)) 7 = tf 9 ∧
    reg (stage r (k+31)) 5 = tf 8 ∧
    reg (stage r (k+31)) 8 = tf 7 ∧
    reg (stage r (k+31)) 9 = tf 6 ∧
    reg (stage r (k+31)) 10 = tf 5 ∧
    reg (stage r (k+31)) 11 = maskRflags (tf 19) ∧
    reg (stage r (k+31)) 12 = tf 3 ∧
    reg (stage r (k+31)) 13 = tf 2 ∧
    reg (stage r (k+31)) 14 = tf 1 ∧
    reg (stage r (k+31)) 15 = tf 0 ∧
    (stage r (k+31)).RFLAGS = BitVec.or (BitVec.and (maskRflags (tf 19)) 0x00000000003C7FD7#64) 2#64 ∧
    TrapKept (stage r k) (stage r (k+31)) := by
  let tf (j : Nat) := memLoad (r.state k).cpu.external (kstackTf + num (8 * j)) 64
  have stillLoad {m : Nat} (st : Still r k m) (j : Nat) (hj : j < 22) :
      memLoad (r.state m).cpu.external (kstackTf + num (8 * j)) 64 = tf j := by
    apply memLoad_congr; intro b hb
    have hk : kstackTf.toNat = 0x123ff50 := rfl
    have hpos : (kstackTf + num (8 * j)).toNat = 0x123ff50 + 8 * j := by
      unfold num; rw [Pipes.small_add (by omega), hk]
    have ba := Pipes.small_add (a := kstackTf + num (8 * j)) (i := b) (by omega)
    simp only [memByte, PhysicalMemory.read]; rw [st.frame _ (by omega)]
  have stillStk {m : Nat} (st : Still r k m) : StackBacked (r.state m).cpu.external :=
    stk.flow (Flow.plain (P := NoMask) st)
  obtain ⟨h4, st4, rdi4, _⟩ := trapExitToSysret o h rsp rax0
  letI := binding r (k+4); letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step5, e5⟩ := plain h4 0x2070cb
    (mov_r64_r64_effect_step 0x2070c8 0x48 0xfc (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2070c8 0x48 0xfc (by decide) rfl)
    h4.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  have p5 : Changed r (k+4) root 0x2070cb 4 (reg (stage r (k+4)) 7) :=
    Fetched.change step5 o e5.writes (fun j ne =>
      e5.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4, .rip]; simp; exact ne) rfl)
  have st5 : Still r k (k+5) := st4.trans p5.still
  have rsp5 : reg (stage r (k+5)) 4 = kstackTf := p5.val.trans rdi4
  obtain ⟨p6, fl6⟩ := cmpMem64Imm8Step o p5.dest 0x48 (by decide) (.sib 4 none 0 (.d32 0x90))
    (by decide) (by decide) (by decide) 0x2b
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+5)) 4 + 0x90 = kstackTf + num (8 * 18); rw [rsp5]; decide)
    (tfBackedAt (stillStk st5) 18 (by decide))
  have c7 : cc (stage r (k+6)) 5 = false := by
    rw [fl6, stillLoad st5 18 (by decide)]; dsimp only [tf]; rw [hCs]; decide
  have p7 := cond32 o (rebase (q := 0x2070d4) p6.dest (by decide)) 5 0xee false c7
    (by constructor; decide; decide; kernel_rfl) (by decide)
  have st7 : Still r k (k+7) := (st5.trans p6.still).trans p7.still
  have rsp7 : reg (stage r (k+7)) 4 = kstackTf := (p7.regs 4).trans ((p6.regs 4).trans rsp5)
  obtain ⟨p8, fl8⟩ := cmpMem64Imm8Step o (rebase (q := 0x2070da) p7.dest (by decide)) 0x48 (by decide) (.sib 4 none 0 (.d32 0xa8))
    (by decide) (by decide) (by decide) 0x23
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+7)) 4 + 0xa8 = kstackTf + num (8 * 21); rw [rsp7]; decide)
    (tfBackedAt (stillStk st7) 21 (by decide))
  have c9 : cc (stage r (k+8)) 5 = false := by
    rw [fl8, stillLoad st7 21 (by decide)]; dsimp only [tf]; rw [hSs]; decide
  have p9 := cond32 o (rebase (q := 0x2070e3) p8.dest (by decide)) 5 0xdf false c9
    (by constructor; decide; decide; kernel_rfl) (by decide)
  have st9 : Still r k (k+9) := (st7.trans p8.still).trans p9.still
  have rsp9 : reg (stage r (k+9)) 4 = kstackTf := (p9.regs 4).trans ((p8.regs 4).trans rsp7)
  have p10 := load64Step o (rebase (q := 0x2070e9) p9.dest (by decide)) 0x48 (by decide) (.sib 4 none 0 (.d32 0x88))
    (by decide) (by decide) (by decide) 1 (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+9)) 4 + 0x88 = kstackTf + num (8 * 17); rw [rsp9]; decide)
    (tfBackedAt (stillStk st9) 17 (by decide))
  have hr1_10 : gprNumber 0 (rexR (UInt8.toBitVec 0x48)) 1 = 1 := by decide
  have rcx10 : reg (stage r (k+10)) 1 = tf 17 := (hr1_10 ▸ p10.val).trans (stillLoad st9 17 (by decide))
  have rsp10 : reg (stage r (k+10)) 4 = kstackTf := (p10.other 4 (by rw [hr1_10]; decide)).trans rsp9
  letI := binding r (k+10); letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  have h10' : Reached r (k+10) root 0x2070f1 := rebase p10.dest (by decide)
  obtain ⟨_, step11, e11⟩ := plain h10' 0x2070f4
    (mov_r64_r64_effect_step 0x2070f1 0x48 0xc8 (by decide) rfl)
    (mov_r64_r64_effect_exact 0x2070f1 0x48 0xc8 (by decide) rfl)
    h10'.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  have p11 : Changed r (k+10) root 0x2070f4 0 (reg (stage r (k+10)) 1) :=
    Fetched.change step11 o e11.writes (fun j ne =>
      e11.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0, .rip]; simp; exact ne) rfl)
  obtain ⟨p12, fl12⟩ := shr64Imm8Step o p11.dest 0x48 0xe8 0x2f (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
  have hr0_12 : gprNumber 0 (rexB (UInt8.toBitVec 0x48)) (modrmRm 0xe8) = 0 := by decide
  have c13 : cc (stage r (k+12)) 5 = false := by
    have hfl := fl12 (by decide)
    rw [hr0_12, p11.val, rcx10] at hfl
    have hsh : shiftCount 64 (0x2f : UInt8).toBitVec = 47 := by decide
    rw [hsh, shr47_eq_zero hRip] at hfl
    exact hfl
  have p13 := cond32 o (rebase (q := 0x2070f8) p12.dest (by decide)) 5 0xca false c13
    (by constructor; decide; decide; kernel_rfl) (by decide)
  have st13 : Still r k (k+13) := (((st9.trans p10.still).trans p11.still).trans p12.still).trans p13.still
  have rsp13 : reg (stage r (k+13)) 4 = kstackTf :=
    (p13.regs 4).trans ((p12.other 4 (by rw [hr0_12]; decide)).trans ((p11.other 4 (by decide)).trans rsp10))
  have rcx13 : reg (stage r (k+13)) 1 = tf 17 :=
    (p13.regs 1).trans ((p12.other 1 (by rw [hr0_12]; decide)).trans ((p11.other 1 (by decide)).trans rcx10))
  have p14 := load64Step o (rebase (q := 0x2070fe) p13.dest (by decide)) 0x4c (by decide) (.sib 4 none 0 (.d32 0x98))
    (by decide) (by decide) (by decide) 3 (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+13)) 4 + 0x98 = kstackTf + num (8 * 19); rw [rsp13]; decide)
    (tfBackedAt (stillStk st13) 19 (by decide))
  have hr11_14 : gprNumber 0 (rexR (UInt8.toBitVec 0x4c)) 3 = 11 := by decide
  have r11_14 : reg (stage r (k+14)) 11 = tf 19 := (hr11_14 ▸ p14.val).trans (stillLoad st13 19 (by decide))
  have p15 := and64Imm32Step o (rebase (q := 0x207106) p14.dest (by decide)) 0x49 0xe3 0xffff8cff (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
  have hr11_15 : gprNumber 0 (rexB (UInt8.toBitVec 0x49)) (modrmRm 0xe3) = 11 := by decide
  have p16 := or64Imm8Step o (rebase (q := 0x20710d) p15.dest (by decide)) 0x49 0xcb 0x02 (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
  have hr11_16 : gprNumber 0 (rexB (UInt8.toBitVec 0x49)) (modrmRm 0xcb) = 11 := by decide
  have st16 : Still r k (k+16) := ((st13.trans p14.still).trans p15.still).trans p16.still
  have rsp16 : reg (stage r (k+16)) 4 = kstackTf :=
    (p16.other 4 (by rw [hr11_16]; decide)).trans ((p15.other 4 (by rw [hr11_15]; decide)).trans
      ((p14.other 4 (by rw [hr11_14]; decide)).trans rsp13))
  have rcx16 : reg (stage r (k+16)) 1 = tf 17 :=
    (p16.other 1 (by rw [hr11_16]; decide)).trans ((p15.other 1 (by rw [hr11_15]; decide)).trans
      ((p14.other 1 (by rw [hr11_14]; decide)).trans rcx13))
  have r11_16 : reg (stage r (k+16)) 11 = maskRflags (tf 19) := by
    have h1 := hr11_16 ▸ p16.val
    have h2 := hr11_15 ▸ p15.val
    rw [h1, h2, r11_14]; rfl
  have ldStep (m : Nat) (pc0 pc1 : Word) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec)
      (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
      (dst : BitVec 3) (dreg : BitVec 5) (hd : gprNumber 0 (rexR rex.toBitVec) dst = dreg)
      (idx : Nat) (hidx : idx < 22)
      (hm : Reached r m root pc0) (stm : Still r k m) (hrsp : reg (stage r m) 4 = kstackTf)
      (part : Slice pc0 (rex :: 0x8B :: am.modrm dst :: am.tail))
      (hnext : pc0 + BitVec.ofNat 64 (3 + am.tail.length) = pc1)
      (haddr : am.addr (stage r m) (pc0 + BitVec.ofNat 64 (3 + am.tail.length)) = kstackTf + num (8 * idx)) :
      Reached r (m+1) root pc1 ∧ Still r k (m+1) ∧ reg (stage r (m+1)) dreg = tf idx ∧
      (∀ j, j ≠ dreg → reg (stage r (m+1)) j = reg (stage r m) j) := by
    have p := load64Step o hm rex hrex am hv hx hb dst part haddr (tfBackedAt (stillStk stm) idx hidx)
    exact ⟨rebase p.dest hnext, stm.trans p.still,
      (hd ▸ p.val).trans (stillLoad stm idx hidx), fun j hj => p.other j (by rw [hd]; exact hj)⟩
  obtain ⟨h17, st17, v15, o17⟩ := ldStep (k+16) 0x207111 0x207115 0x4c (by decide) (.sib 4 none 0 .none)
    (by decide) (by decide) (by decide) 7 15 (by decide) 0 (by decide) (rebase p16.dest (by decide)) st16 rsp16
    (by constructor; decide; decide; kernel_rfl) (by decide) (by change reg _ 4 + 0 = _; rw [rsp16]; decide)
  have rsp17 : reg (stage r (k+17)) 4 = kstackTf := (o17 4 (by decide)).trans rsp16
  obtain ⟨h18, st18, v14, o18⟩ := ldStep (k+17) 0x207115 0x20711a 0x4c (by decide) (.sib 4 none 0 (.d8 0x08))
    (by decide) (by decide) (by decide) 6 14 (by decide) 1 (by decide) h17 st17 rsp17
    (by constructor; decide; decide; kernel_rfl) (by decide) (by change reg _ 4 + _ = _; rw [rsp17]; decide)
  have rsp18 : reg (stage r (k+18)) 4 = kstackTf := (o18 4 (by decide)).trans rsp17
  obtain ⟨h19, st19, v13, o19⟩ := ldStep (k+18) 0x20711a 0x20711f 0x4c (by decide) (.sib 4 none 0 (.d8 0x10))
    (by decide) (by decide) (by decide) 5 13 (by decide) 2 (by decide) h18 st18 rsp18
    (by constructor; decide; decide; kernel_rfl) (by decide) (by change reg _ 4 + _ = _; rw [rsp18]; decide)
  have rsp19 : reg (stage r (k+19)) 4 = kstackTf := (o19 4 (by decide)).trans rsp18
  obtain ⟨h20, st20, v12, o20⟩ := ldStep (k+19) 0x20711f 0x207124 0x4c (by decide) (.sib 4 none 0 (.d8 0x18))
    (by decide) (by decide) (by decide) 4 12 (by decide) 3 (by decide) h19 st19 rsp19
    (by constructor; decide; decide; kernel_rfl) (by decide) (by change reg _ 4 + _ = _; rw [rsp19]; decide)
  have rsp20 : reg (stage r (k+20)) 4 = kstackTf := (o20 4 (by decide)).trans rsp19
  obtain ⟨h21, st21, v10, o21⟩ := ldStep (k+20) 0x207124 0x207129 0x4c (by decide) (.sib 4 none 0 (.d8 0x28))
    (by decide) (by decide) (by decide) 2 10 (by decide) 5 (by decide) h20 st20 rsp20
    (by constructor; decide; decide; kernel_rfl) (by decide) (by change reg _ 4 + _ = _; rw [rsp20]; decide)
  have rsp21 : reg (stage r (k+21)) 4 = kstackTf := (o21 4 (by decide)).trans rsp20
  obtain ⟨h22, st22, v9, o22⟩ := ldStep (k+21) 0x207129 0x20712e 0x4c (by decide) (.sib 4 none 0 (.d8 0x30))
    (by decide) (by decide) (by decide) 1 9 (by decide) 6 (by decide) h21 st21 rsp21
    (by constructor; decide; decide; kernel_rfl) (by decide) (by change reg _ 4 + _ = _; rw [rsp21]; decide)
  have rsp22 : reg (stage r (k+22)) 4 = kstackTf := (o22 4 (by decide)).trans rsp21
  obtain ⟨h23, st23, v8, o23⟩ := ldStep (k+22) 0x20712e 0x207133 0x4c (by decide) (.sib 4 none 0 (.d8 0x38))
    (by decide) (by decide) (by decide) 0 8 (by decide) 7 (by decide) h22 st22 rsp22
    (by constructor; decide; decide; kernel_rfl) (by decide) (by change reg _ 4 + _ = _; rw [rsp22]; decide)
  have rsp23 : reg (stage r (k+23)) 4 = kstackTf := (o23 4 (by decide)).trans rsp22
  obtain ⟨h24, st24, v5, o24⟩ := ldStep (k+23) 0x207133 0x207138 0x48 (by decide) (.sib 4 none 0 (.d8 0x40))
    (by decide) (by decide) (by decide) 5 5 (by decide) 8 (by decide) h23 st23 rsp23
    (by constructor; decide; decide; kernel_rfl) (by decide) (by change reg _ 4 + _ = _; rw [rsp23]; decide)
  have rsp24 : reg (stage r (k+24)) 4 = kstackTf := (o24 4 (by decide)).trans rsp23
  obtain ⟨h25, st25, v7, o25⟩ := ldStep (k+24) 0x207138 0x20713d 0x48 (by decide) (.sib 4 none 0 (.d8 0x48))
    (by decide) (by decide) (by decide) 7 7 (by decide) 9 (by decide) h24 st24 rsp24
    (by constructor; decide; decide; kernel_rfl) (by decide) (by change reg _ 4 + _ = _; rw [rsp24]; decide)
  have rsp25 : reg (stage r (k+25)) 4 = kstackTf := (o25 4 (by decide)).trans rsp24
  obtain ⟨h26, st26, v6, o26⟩ := ldStep (k+25) 0x20713d 0x207142 0x48 (by decide) (.sib 4 none 0 (.d8 0x50))
    (by decide) (by decide) (by decide) 6 6 (by decide) 10 (by decide) h25 st25 rsp25
    (by constructor; decide; decide; kernel_rfl) (by decide) (by change reg _ 4 + _ = _; rw [rsp25]; decide)
  have rsp26 : reg (stage r (k+26)) 4 = kstackTf := (o26 4 (by decide)).trans rsp25
  obtain ⟨h27, st27, v2, o27⟩ := ldStep (k+26) 0x207142 0x207147 0x48 (by decide) (.sib 4 none 0 (.d8 0x58))
    (by decide) (by decide) (by decide) 2 2 (by decide) 11 (by decide) h26 st26 rsp26
    (by constructor; decide; decide; kernel_rfl) (by decide) (by change reg _ 4 + _ = _; rw [rsp26]; decide)
  have rsp27 : reg (stage r (k+27)) 4 = kstackTf := (o27 4 (by decide)).trans rsp26
  obtain ⟨h28, st28, v3, o28⟩ := ldStep (k+27) 0x207147 0x20714c 0x48 (by decide) (.sib 4 none 0 (.d8 0x68))
    (by decide) (by decide) (by decide) 3 3 (by decide) 13 (by decide) h27 st27 rsp27
    (by constructor; decide; decide; kernel_rfl) (by decide) (by change reg _ 4 + _ = _; rw [rsp27]; decide)
  have rsp28 : reg (stage r (k+28)) 4 = kstackTf := (o28 4 (by decide)).trans rsp27
  obtain ⟨h29, st29, v0, o29⟩ := ldStep (k+28) 0x20714c 0x207151 0x48 (by decide) (.sib 4 none 0 (.d8 0x70))
    (by decide) (by decide) (by decide) 0 0 (by decide) 14 (by decide) h28 st28 rsp28
    (by constructor; decide; decide; kernel_rfl) (by decide) (by change reg _ 4 + _ = _; rw [rsp28]; decide)
  have rsp29 : reg (stage r (k+29)) 4 = kstackTf := (o29 4 (by decide)).trans rsp28
  obtain ⟨h30, st30, v4, o30⟩ := ldStep (k+29) 0x207151 0x207159 0x48 (by decide) (.sib 4 none 0 (.d32 0xa0))
    (by decide) (by decide) (by decide) 4 4 (by decide) 20 (by decide) h29 st29 rsp29
    (by constructor; decide; decide; kernel_rfl) (by decide) (by change reg _ 4 + _ = _; rw [rsp29]; decide)
  have rcx30 : reg (stage r (k+30)) 1 = tf 17 := by
    rw [o30 1 (by decide), o29 1 (by decide), o28 1 (by decide), o27 1 (by decide),
        o26 1 (by decide), o25 1 (by decide), o24 1 (by decide), o23 1 (by decide),
        o22 1 (by decide), o21 1 (by decide), o20 1 (by decide), o19 1 (by decide),
        o18 1 (by decide), o17 1 (by decide), rcx16]
  have r11_30 : reg (stage r (k+30)) 11 = maskRflags (tf 19) := by
    rw [o30 11 (by decide), o29 11 (by decide), o28 11 (by decide), o27 11 (by decide),
        o26 11 (by decide), o25 11 (by decide), o24 11 (by decide), o23 11 (by decide),
        o22 11 (by decide), o21 11 (by decide), o20 11 (by decide), o19 11 (by decide),
        o18 11 (by decide), o17 11 (by decide), r11_16]
  obtain ⟨land, rip31, regs31, rfl31, _, _, kept31⟩ := sysretqStep o h30
    (hw.ofFixed st30.high.fixed) (by rw [rcx30]; exact hRip)
    (by constructor; decide; decide; kernel_rfl)
  refine ⟨land.prepend (.plain st30),
    rip31.trans rcx30,
    (regs31 4).trans v4,
    (regs31 0).trans ((o30 0 (by decide)).trans v0),
    (regs31 3).trans ((o30 3 (by decide)).trans ((o29 3 (by decide)).trans v3)),
    (regs31 1).trans rcx30,
    (regs31 2).trans ((o30 2 (by decide)).trans ((o29 2 (by decide)).trans ((o28 2 (by decide)).trans v2))),
    (regs31 6).trans ((o30 6 (by decide)).trans ((o29 6 (by decide)).trans ((o28 6 (by decide)).trans ((o27 6 (by decide)).trans v6)))),
    (regs31 7).trans ((o30 7 (by decide)).trans ((o29 7 (by decide)).trans ((o28 7 (by decide)).trans ((o27 7 (by decide)).trans ((o26 7 (by decide)).trans v7))))),
    (regs31 5).trans ((o30 5 (by decide)).trans ((o29 5 (by decide)).trans ((o28 5 (by decide)).trans ((o27 5 (by decide)).trans ((o26 5 (by decide)).trans ((o25 5 (by decide)).trans v5)))))),
    (regs31 8).trans ((o30 8 (by decide)).trans ((o29 8 (by decide)).trans ((o28 8 (by decide)).trans ((o27 8 (by decide)).trans ((o26 8 (by decide)).trans ((o25 8 (by decide)).trans ((o24 8 (by decide)).trans v8))))))),
    (regs31 9).trans ((o30 9 (by decide)).trans ((o29 9 (by decide)).trans ((o28 9 (by decide)).trans ((o27 9 (by decide)).trans ((o26 9 (by decide)).trans ((o25 9 (by decide)).trans ((o24 9 (by decide)).trans ((o23 9 (by decide)).trans v9)))))))),
    (regs31 10).trans ((o30 10 (by decide)).trans ((o29 10 (by decide)).trans ((o28 10 (by decide)).trans ((o27 10 (by decide)).trans ((o26 10 (by decide)).trans ((o25 10 (by decide)).trans ((o24 10 (by decide)).trans ((o23 10 (by decide)).trans ((o22 10 (by decide)).trans v10))))))))),
    (regs31 11).trans r11_30,
    (regs31 12).trans ((o30 12 (by decide)).trans ((o29 12 (by decide)).trans ((o28 12 (by decide)).trans ((o27 12 (by decide)).trans ((o26 12 (by decide)).trans ((o25 12 (by decide)).trans ((o24 12 (by decide)).trans ((o23 12 (by decide)).trans ((o22 12 (by decide)).trans ((o21 12 (by decide)).trans v12)))))))))),
    (regs31 13).trans ((o30 13 (by decide)).trans ((o29 13 (by decide)).trans ((o28 13 (by decide)).trans ((o27 13 (by decide)).trans ((o26 13 (by decide)).trans ((o25 13 (by decide)).trans ((o24 13 (by decide)).trans ((o23 13 (by decide)).trans ((o22 13 (by decide)).trans ((o21 13 (by decide)).trans ((o20 13 (by decide)).trans v13))))))))))),
    (regs31 14).trans ((o30 14 (by decide)).trans ((o29 14 (by decide)).trans ((o28 14 (by decide)).trans ((o27 14 (by decide)).trans ((o26 14 (by decide)).trans ((o25 14 (by decide)).trans ((o24 14 (by decide)).trans ((o23 14 (by decide)).trans ((o22 14 (by decide)).trans ((o21 14 (by decide)).trans ((o20 14 (by decide)).trans ((o19 14 (by decide)).trans v14)))))))))))),
    (regs31 15).trans ((o30 15 (by decide)).trans ((o29 15 (by decide)).trans ((o28 15 (by decide)).trans ((o27 15 (by decide)).trans ((o26 15 (by decide)).trans ((o25 15 (by decide)).trans ((o24 15 (by decide)).trans ((o23 15 (by decide)).trans ((o22 15 (by decide)).trans ((o21 15 (by decide)).trans ((o20 15 (by decide)).trans ((o19 15 (by decide)).trans ((o18 15 (by decide)).trans v15))))))))))))),
    by rw [rfl31, r11_30],
    (TrapKept.ofFixed st30.high.fixed).trans kept31⟩

theorem trapExitIretq (o : Ordinary r) (h : Reached r k root 0x2070b7)
    (rsp : reg (stage r k) 4 = kstackTf) (raxNe : reg (stage r k) 0 ≠ 0)
    (stk : StackBacked (r.state k).cpu.external)
    (hCs : memLoad (r.state k).cpu.external (kstackTf + num (8 * 18)) 64 = 0x2b)
    (hSs : memLoad (r.state k).cpu.external (kstackTf + num (8 * 21)) 64 = 0x23)
    (hRip : (memLoad (r.state k).cpu.external (kstackTf + num (8 * 17)) 64).toNat < 2^47)
    (hRsp : (memLoad (r.state k).cpu.external (kstackTf + num (8 * 20)) 64).toNat < 2^47)
    (hw : let tf (j : Nat) := memLoad (r.state k).cpu.external (kstackTf + num (8 * j)) 64
          let f : HardwareFrame := ⟨tf 17, 0x2b#16, maskRflags (tf 19), tf 20, 0x23#16⟩
          @IretHW (binding r (k+34)) (stage r (k+34)) f) :
    let tf (j : Nat) := memLoad (r.state k).cpu.external (kstackTf + num (8 * j)) 64
    UserLanded r k (k+35) root IretMask ∧
    (stage r (k+35)).RIP = tf 17 ∧
    reg (stage r (k+35)) 4 = tf 20 ∧
    reg (stage r (k+35)) 0 = tf 14 ∧
    reg (stage r (k+35)) 3 = tf 13 ∧
    reg (stage r (k+35)) 1 = tf 12 ∧
    reg (stage r (k+35)) 2 = tf 11 ∧
    reg (stage r (k+35)) 6 = tf 10 ∧
    reg (stage r (k+35)) 7 = tf 9 ∧
    reg (stage r (k+35)) 5 = tf 8 ∧
    reg (stage r (k+35)) 8 = tf 7 ∧
    reg (stage r (k+35)) 9 = tf 6 ∧
    reg (stage r (k+35)) 10 = tf 5 ∧
    reg (stage r (k+35)) 11 = tf 4 ∧
    reg (stage r (k+35)) 12 = tf 3 ∧
    reg (stage r (k+35)) 13 = tf 2 ∧
    reg (stage r (k+35)) 14 = tf 1 ∧
    reg (stage r (k+35)) 15 = tf 0 ∧
    memLoad (r.state (k+35)).cpu.external 0x123ffe8 64 = maskRflags (tf 19) := by
  let tf (j : Nat) := memLoad (r.state k).cpu.external (kstackTf + num (8 * j)) 64
  have stillLoad {m : Nat} (st : Still r k m) (j : Nat) (hj : j < 22) :
      memLoad (r.state m).cpu.external (kstackTf + num (8 * j)) 64 = tf j := by
    apply memLoad_congr; intro b hb
    have hk : kstackTf.toNat = 0x123ff50 := rfl
    have hpos : (kstackTf + num (8 * j)).toNat = 0x123ff50 + 8 * j := by
      unfold num; rw [Pipes.small_add (by omega), hk]
    have ba := Pipes.small_add (a := kstackTf + num (8 * j)) (i := b) (by omega)
    simp only [memByte, PhysicalMemory.read]; rw [st.frame _ (by omega)]
  have stillStk {m : Nat} (st : Still r k m) : StackBacked (r.state m).cpu.external :=
    stk.flow (Flow.plain (P := NoMask) st)
  obtain ⟨h3, st3, rdi3, _⟩ := trapExitToIret o h rsp raxNe
  letI := binding r (k+3); letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_, step4, e4⟩ := plain h3 0x20715f
    (mov_r64_r64_effect_step 0x20715c 0x48 0xfc (by decide) rfl)
    (mov_r64_r64_effect_exact 0x20715c 0x48 0xfc (by decide) rfl)
    h3.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  have p4 : Changed r (k+3) root 0x20715f 4 (reg (stage r (k+3)) 7) :=
    Fetched.change step4 o e4.writes (fun j ne =>
      e4.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4, .rip]; simp; exact ne) rfl)
  have st4 : Still r k (k+4) := st3.trans p4.still
  have rsp4 : reg (stage r (k+4)) 4 = kstackTf := p4.val.trans rdi3
  obtain ⟨p5, fl5⟩ := cmpMem64Imm8Step o p4.dest 0x48 (by decide) (.sib 4 none 0 (.d32 0x90))
    (by decide) (by decide) (by decide) 0x2b
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+4)) 4 + 0x90 = kstackTf + num (8 * 18); rw [rsp4]; decide)
    (tfBackedAt (stillStk st4) 18 (by decide))
  have p6 := cond8 o (rebase (q := 0x207168) p5.dest (by decide)) 5 0x5e false
    (by rw [fl5, stillLoad st4 18 (by decide)]; dsimp only [tf]; rw [hCs]; decide)
    (by constructor; decide; decide; kernel_rfl) (by decide)
  have st6 : Still r k (k+6) := (st4.trans p5.still).trans p6.still
  have rsp6 : reg (stage r (k+6)) 4 = kstackTf := (p6.regs 4).trans ((p5.regs 4).trans rsp4)
  obtain ⟨p7, fl7⟩ := cmpMem64Imm8Step o (rebase (q := 0x20716a) p6.dest (by decide)) 0x48 (by decide) (.sib 4 none 0 (.d32 0xa8))
    (by decide) (by decide) (by decide) 0x23
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+6)) 4 + 0xa8 = kstackTf + num (8 * 21); rw [rsp6]; decide)
    (tfBackedAt (stillStk st6) 21 (by decide))
  have p8 := cond8 o (rebase (q := 0x207173) p7.dest (by decide)) 5 0x53 false
    (by rw [fl7, stillLoad st6 21 (by decide)]; dsimp only [tf]; rw [hSs]; decide)
    (by constructor; decide; decide; kernel_rfl) (by decide)
  have st8 : Still r k (k+8) := (st6.trans p7.still).trans p8.still
  have rsp8 : reg (stage r (k+8)) 4 = kstackTf := (p8.regs 4).trans ((p7.regs 4).trans rsp6)
  have p9 := load64Step o (rebase (q := 0x207175) p8.dest (by decide)) 0x48 (by decide) (.sib 4 none 0 (.d32 0x88))
    (by decide) (by decide) (by decide) 0 (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+8)) 4 + 0x88 = kstackTf + num (8 * 17); rw [rsp8]; decide)
    (tfBackedAt (stillStk st8) 17 (by decide))
  have hr0_9 : gprNumber 0 (rexR (UInt8.toBitVec 0x48)) 0 = 0 := by decide
  have rax9 : reg (stage r (k+9)) 0 = tf 17 := (hr0_9 ▸ p9.val).trans (stillLoad st8 17 (by decide))
  obtain ⟨p10, fl10⟩ := shr64Imm8Step o (rebase (q := 0x20717d) p9.dest (by decide)) 0x48 0xe8 0x2f (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
  have hr0_10 : gprNumber 0 (rexB (UInt8.toBitVec 0x48)) (modrmRm 0xe8) = 0 := by decide
  have c11 : cc (stage r (k+10)) 5 = false := by
    have hfl := fl10 (by decide)
    rw [hr0_10, rax9] at hfl
    have hsh : shiftCount 64 (0x2f : UInt8).toBitVec = 47 := by decide
    rw [hsh, shr47_eq_zero hRip] at hfl; exact hfl
  have p11 := cond8 o (rebase (q := 0x207181) p10.dest (by decide)) 5 0x45 false c11
    (by constructor; decide; decide; kernel_rfl) (by decide)
  have st11 : Still r k (k+11) := ((st8.trans p9.still).trans p10.still).trans p11.still
  have rsp11 : reg (stage r (k+11)) 4 = kstackTf :=
    (p11.regs 4).trans ((p10.other 4 (by rw [hr0_10]; decide)).trans ((p9.other 4 (by rw [hr0_9]; decide)).trans rsp8))
  have p12 := load64Step o (rebase (q := 0x207183) p11.dest (by decide)) 0x48 (by decide) (.sib 4 none 0 (.d32 0xa0))
    (by decide) (by decide) (by decide) 0 (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+11)) 4 + 0xa0 = kstackTf + num (8 * 20); rw [rsp11]; decide)
    (tfBackedAt (stillStk st11) 20 (by decide))
  have rax12 : reg (stage r (k+12)) 0 = tf 20 := (hr0_9 ▸ p12.val).trans (stillLoad st11 20 (by decide))
  obtain ⟨p13, fl13⟩ := shr64Imm8Step o (rebase (q := 0x20718b) p12.dest (by decide)) 0x48 0xe8 0x2f (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
  have c14 : cc (stage r (k+13)) 5 = false := by
    have hfl := fl13 (by decide)
    rw [hr0_10, rax12] at hfl
    have hsh : shiftCount 64 (0x2f : UInt8).toBitVec = 47 := by decide
    rw [hsh, shr47_eq_zero hRsp] at hfl; exact hfl
  have p14 := cond8 o (rebase (q := 0x20718f) p13.dest (by decide)) 5 0x37 false c14
    (by constructor; decide; decide; kernel_rfl) (by decide)
  have st14 : Still r k (k+14) := ((st11.trans p12.still).trans p13.still).trans p14.still
  have rsp14 : reg (stage r (k+14)) 4 = kstackTf :=
    (p14.regs 4).trans ((p13.other 4 (by rw [hr0_10]; decide)).trans ((p12.other 4 (by rw [hr0_9]; decide)).trans rsp11))
  have p15 := load64Step o (rebase (q := 0x207191) p14.dest (by decide)) 0x48 (by decide) (.sib 4 none 0 (.d32 0x98))
    (by decide) (by decide) (by decide) 0 (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+14)) 4 + 0x98 = kstackTf + num (8 * 19); rw [rsp14]; decide)
    (tfBackedAt (stillStk st14) 19 (by decide))
  have rax15 : reg (stage r (k+15)) 0 = tf 19 := (hr0_9 ▸ p15.val).trans (stillLoad st14 19 (by decide))
  have p16 := andRaxImm32Step o (rebase (q := 0x207199) p15.dest (by decide)) 0x48 0xffff8cff (by decide)
    (by constructor; decide; decide; kernel_rfl)
  have p17 := or64Imm8Step o (rebase (q := 0x20719f) p16.dest (by decide)) 0x48 0xc8 0x02 (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
  have hr0_17 : gprNumber 0 (rexB (UInt8.toBitVec 0x48)) (modrmRm 0xc8) = 0 := by decide
  have st17 : Still r k (k+17) := ((st14.trans p15.still).trans p16.still).trans p17.still
  have rsp17 : reg (stage r (k+17)) 4 = kstackTf :=
    (p17.other 4 (by rw [hr0_17]; decide)).trans ((p16.other 4 (by decide)).trans
      ((p15.other 4 (by rw [hr0_9]; decide)).trans rsp14))
  have rax17 : reg (stage r (k+17)) 0 = maskRflags (tf 19) := by
    have h1 := hr0_17 ▸ p17.val
    rw [h1, p16.val, rax15]; rfl
  obtain ⟨h18, aft17, _, _, regs17, fl17raw⟩ := store64Step o (rebase (q := 0x2071a3) p17.dest (by decide)) 0x48 (by decide)
    (.sib 4 none 0 (.d32 0x98)) (by decide) (by decide) (by decide) 0
    (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r (k+17)) 4 + 0x98 = 0x123ffe8; rw [rsp17]; decide)
    ((stillStk st17).cell (by decide) (by decide)).writable (by decide)
  have fl18 : Flow r k (k+18) IretMask :=
    (Flow.plain st17).trans (fl17raw.allow fun _ hy => hy)
  have rsp18 : reg (stage r (k+18)) 4 = kstackTf := (regs17 4).trans rsp17
  have stk18 : StackBacked (r.state (k+18)).cpu.external := stk.flow fl18
  have rfVal18 : memLoad (r.state (k+18)).cpu.external 0x123ffe8 64 = maskRflags (tf 19) := by
    have eqLoad : memLoad (r.state (k+18)).cpu.external 0x123ffe8 64 =
        memLoad (memStore (r.state (k+17)).cpu.external 0x123ffe8 (maskRflags (tf 19))) 0x123ffe8 64 := by
      apply memLoad_congr; intro j hj
      have he8 : (0x123ffe8 : Word).toNat = 0x123ffe8 := rfl
      have ba := Pipes.small_add (a := (0x123ffe8 : Word)) (i := j) (by omega)
      simp only [memByte, PhysicalMemory.read]
      rw [aft17 _ (by omega), hr0_9, rax17]
    exact eqLoad.trans (memLoad_memStore _ _ (by decide) (by decide) _)
  have cont18 (j : Nat) (hj : j < 15) :
      Contains (r.state (k+18)).cpu.external (kstackTf + num (8 * j)) (tf j) := by
    have hk : kstackTf.toNat = 0x123ff50 := rfl
    have hpos : (kstackTf + num (8 * j)).toNat = 0x123ff50 + 8 * j := by
      unfold num; rw [Pipes.small_add (by omega), hk]
    refine ⟨stk18.cell (by have := stackFloor_max; omega) (by omega), ?_⟩
    apply memLoad_congr; intro b hb
    have ba := Pipes.small_add (a := kstackTf + num (8 * j)) (i := b) (by omega)
    simp only [memByte, PhysicalMemory.read]
    rw [fl18.frame (kstackTf + num (8 * j) + BitVec.ofNat 64 b) (.inl (by omega)) (by unfold IretMask; omega)]
  have popStep (m : Nat) (pc0 pc1 : Word) (hi : Bool) (op : UInt8) (hop : PopOpcode op)
      (dreg : BitVec 5) (hd : gprNumber 0 (if hi then 1 else 0) (opcodeReg op) = dreg) (hne4 : dreg ≠ 4)
      (idx : Nat) (hidx : idx < 15)
      (hm : Reached r m root pc0) (stm : Still r (k+18) m)
      (hrsp : reg (stage r m) 4 = kstackTf + num (8 * idx))
      (part : Slice pc0 (if hi then [0x41, op] else [op]))
      (hnext : pc0 + (if hi then 2 else 1) = pc1) :
      Reached r (m+1) root pc1 ∧ Still r (k+18) (m+1) ∧
      reg (stage r (m+1)) 4 = kstackTf + num (8 * (idx + 1)) ∧
      reg (stage r (m+1)) dreg = tf idx ∧
      (∀ j, j ≠ dreg → j ≠ 4 → reg (stage r (m+1)) j = reg (stage r m) j) := by
    have hspStep : kstackTf + num (8 * idx) + 8 = kstackTf + num (8 * (idx + 1)) := by
      unfold num; rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    cases hi with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hd part hnext
      have p := pop o hm hrsp ((cont18 idx hidx).move stm.frame) op hop (by rw [hd]; exact hne4) part
      exact ⟨rebase p.dest hnext, stm.trans p.still, p.ptr.trans hspStep,
        hd ▸ p.val, fun j hj h4 => p.regs j (by rw [hd]; exact hj) h4⟩
    | true =>
      simp only [↓reduceIte] at hd part hnext
      have p := popHi o hm hrsp ((cont18 idx hidx).move stm.frame) op hop (by rw [hd]; exact hne4) part
      exact ⟨rebase p.dest hnext, stm.trans p.still, p.ptr.trans hspStep,
        hd ▸ p.val, fun j hj h4 => p.regs j (by rw [hd]; exact hj) h4⟩
  have st18_0 : Still r (k+18) (k+18) := ⟨Nat.le_refl _, by intros; omega, by intros; omega, ⟨fun _ _ => rfl, rfl⟩⟩
  obtain ⟨h19, st19, rsp19, v15, o19⟩ := popStep (k+18) 0x2071ab 0x2071ad true 0x5f (by unfold PopOpcode; decide) 15 (by decide) (by decide) 0 (by decide) (rebase h18 (by decide)) st18_0 (by rw [rsp18]; decide) (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨h20, st20, rsp20, v14, o20⟩ := popStep (k+19) 0x2071ad 0x2071af true 0x5e (by unfold PopOpcode; decide) 14 (by decide) (by decide) 1 (by decide) h19 st19 rsp19 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨h21, st21, rsp21, v13, o21⟩ := popStep (k+20) 0x2071af 0x2071b1 true 0x5d (by unfold PopOpcode; decide) 13 (by decide) (by decide) 2 (by decide) h20 st20 rsp20 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨h22, st22, rsp22, v12, o22⟩ := popStep (k+21) 0x2071b1 0x2071b3 true 0x5c (by unfold PopOpcode; decide) 12 (by decide) (by decide) 3 (by decide) h21 st21 rsp21 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨h23, st23, rsp23, v11, o23⟩ := popStep (k+22) 0x2071b3 0x2071b5 true 0x5b (by unfold PopOpcode; decide) 11 (by decide) (by decide) 4 (by decide) h22 st22 rsp22 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨h24, st24, rsp24, v10, o24⟩ := popStep (k+23) 0x2071b5 0x2071b7 true 0x5a (by unfold PopOpcode; decide) 10 (by decide) (by decide) 5 (by decide) h23 st23 rsp23 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨h25, st25, rsp25, v9, o25⟩  := popStep (k+24) 0x2071b7 0x2071b9 true 0x59 (by unfold PopOpcode; decide) 9  (by decide) (by decide) 6 (by decide) h24 st24 rsp24 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨h26, st26, rsp26, v8, o26⟩  := popStep (k+25) 0x2071b9 0x2071bb true 0x58 (by unfold PopOpcode; decide) 8  (by decide) (by decide) 7 (by decide) h25 st25 rsp25 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨h27, st27, rsp27, v5, o27⟩  := popStep (k+26) 0x2071bb 0x2071bc false 0x5d (by unfold PopOpcode; decide) 5 (by decide) (by decide) 8 (by decide) h26 st26 rsp26 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨h28, st28, rsp28, v7, o28⟩  := popStep (k+27) 0x2071bc 0x2071bd false 0x5f (by unfold PopOpcode; decide) 7 (by decide) (by decide) 9 (by decide) h27 st27 rsp27 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨h29, st29, rsp29, v6, o29⟩  := popStep (k+28) 0x2071bd 0x2071be false 0x5e (by unfold PopOpcode; decide) 6 (by decide) (by decide) 10 (by decide) h28 st28 rsp28 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨h30, st30, rsp30, v2, o30⟩  := popStep (k+29) 0x2071be 0x2071bf false 0x5a (by unfold PopOpcode; decide) 2 (by decide) (by decide) 11 (by decide) h29 st29 rsp29 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨h31, st31, rsp31, v1, o31⟩  := popStep (k+30) 0x2071bf 0x2071c0 false 0x59 (by unfold PopOpcode; decide) 1 (by decide) (by decide) 12 (by decide) h30 st30 rsp30 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨h32, st32, rsp32, v3, o32⟩  := popStep (k+31) 0x2071c0 0x2071c1 false 0x5b (by unfold PopOpcode; decide) 3 (by decide) (by decide) 13 (by decide) h31 st31 rsp31 (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨h33, st33, rsp33, v0, o33⟩  := popStep (k+32) 0x2071c1 0x2071c2 false 0x58 (by unfold PopOpcode; decide) 0 (by decide) (by decide) 14 (by decide) h32 st32 rsp32 (by constructor; decide; decide; kernel_rfl) (by decide)
  have p34 := add64Imm8Step o h33 0x48 0xc4 0x10 (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
  have hr4_34 : gprNumber 0 (rexB (UInt8.toBitVec 0x48)) (modrmRm 0xc4) = 4 := by decide
  have fl34 : Flow r k (k+34) IretMask := fl18.trans (.plain (st33.trans p34.still))
  let f : HardwareFrame := ⟨tf 17, 0x2b#16, maskRflags (tf 19), tf 20, 0x23#16⟩
  obtain ⟨land, rip35, rsp35, regs35, _, _, _⟩ := iretqStep o (rebase p34.dest (by decide)) f rfl rfl hRip hw
    (by constructor; decide; decide; kernel_rfl)
  have rfVal35 : memLoad (r.state (k+35)).cpu.external 0x123ffe8 64 = maskRflags (tf 19) := by
    refine (memLoad_congr fun j hj => ?_).trans rfVal18
    have he8 : (0x123ffe8 : Word).toNat = 0x123ffe8 := rfl
    have ba := Pipes.small_add (a := (0x123ffe8 : Word)) (i := j) (by omega)
    simp only [memByte, PhysicalMemory.read]
    rw [(land.frame (0x123ffe8 + BitVec.ofNat 64 j) (.inl (by omega)) id).trans ((st33.trans p34.still).frame _ (by omega))]
  refine ⟨land.prepend fl34, rip35, rsp35,
    (regs35 0 (by decide)).trans ((p34.other 0 (by rw [hr4_34]; decide)).trans v0),
    (regs35 3 (by decide)).trans ((p34.other 3 (by rw [hr4_34]; decide)).trans ((o33 3 (by decide) (by decide)).trans v3)),
    (regs35 1 (by decide)).trans ((p34.other 1 (by rw [hr4_34]; decide)).trans ((o33 1 (by decide) (by decide)).trans ((o32 1 (by decide) (by decide)).trans v1))),
    (regs35 2 (by decide)).trans ((p34.other 2 (by rw [hr4_34]; decide)).trans ((o33 2 (by decide) (by decide)).trans ((o32 2 (by decide) (by decide)).trans ((o31 2 (by decide) (by decide)).trans v2)))),
    (regs35 6 (by decide)).trans ((p34.other 6 (by rw [hr4_34]; decide)).trans ((o33 6 (by decide) (by decide)).trans ((o32 6 (by decide) (by decide)).trans ((o31 6 (by decide) (by decide)).trans ((o30 6 (by decide) (by decide)).trans v6))))),
    (regs35 7 (by decide)).trans ((p34.other 7 (by rw [hr4_34]; decide)).trans ((o33 7 (by decide) (by decide)).trans ((o32 7 (by decide) (by decide)).trans ((o31 7 (by decide) (by decide)).trans ((o30 7 (by decide) (by decide)).trans ((o29 7 (by decide) (by decide)).trans v7)))))),
    (regs35 5 (by decide)).trans ((p34.other 5 (by rw [hr4_34]; decide)).trans ((o33 5 (by decide) (by decide)).trans ((o32 5 (by decide) (by decide)).trans ((o31 5 (by decide) (by decide)).trans ((o30 5 (by decide) (by decide)).trans ((o29 5 (by decide) (by decide)).trans ((o28 5 (by decide) (by decide)).trans v5))))))),
    (regs35 8 (by decide)).trans ((p34.other 8 (by rw [hr4_34]; decide)).trans ((o33 8 (by decide) (by decide)).trans ((o32 8 (by decide) (by decide)).trans ((o31 8 (by decide) (by decide)).trans ((o30 8 (by decide) (by decide)).trans ((o29 8 (by decide) (by decide)).trans ((o28 8 (by decide) (by decide)).trans ((o27 8 (by decide) (by decide)).trans v8)))))))),
    (regs35 9 (by decide)).trans ((p34.other 9 (by rw [hr4_34]; decide)).trans ((o33 9 (by decide) (by decide)).trans ((o32 9 (by decide) (by decide)).trans ((o31 9 (by decide) (by decide)).trans ((o30 9 (by decide) (by decide)).trans ((o29 9 (by decide) (by decide)).trans ((o28 9 (by decide) (by decide)).trans ((o27 9 (by decide) (by decide)).trans ((o26 9 (by decide) (by decide)).trans v9))))))))),
    (regs35 10 (by decide)).trans ((p34.other 10 (by rw [hr4_34]; decide)).trans ((o33 10 (by decide) (by decide)).trans ((o32 10 (by decide) (by decide)).trans ((o31 10 (by decide) (by decide)).trans ((o30 10 (by decide) (by decide)).trans ((o29 10 (by decide) (by decide)).trans ((o28 10 (by decide) (by decide)).trans ((o27 10 (by decide) (by decide)).trans ((o26 10 (by decide) (by decide)).trans ((o25 10 (by decide) (by decide)).trans v10)))))))))),
    (regs35 11 (by decide)).trans ((p34.other 11 (by rw [hr4_34]; decide)).trans ((o33 11 (by decide) (by decide)).trans ((o32 11 (by decide) (by decide)).trans ((o31 11 (by decide) (by decide)).trans ((o30 11 (by decide) (by decide)).trans ((o29 11 (by decide) (by decide)).trans ((o28 11 (by decide) (by decide)).trans ((o27 11 (by decide) (by decide)).trans ((o26 11 (by decide) (by decide)).trans ((o25 11 (by decide) (by decide)).trans ((o24 11 (by decide) (by decide)).trans v11))))))))))),
    (regs35 12 (by decide)).trans ((p34.other 12 (by rw [hr4_34]; decide)).trans ((o33 12 (by decide) (by decide)).trans ((o32 12 (by decide) (by decide)).trans ((o31 12 (by decide) (by decide)).trans ((o30 12 (by decide) (by decide)).trans ((o29 12 (by decide) (by decide)).trans ((o28 12 (by decide) (by decide)).trans ((o27 12 (by decide) (by decide)).trans ((o26 12 (by decide) (by decide)).trans ((o25 12 (by decide) (by decide)).trans ((o24 12 (by decide) (by decide)).trans ((o23 12 (by decide) (by decide)).trans v12)))))))))))),
    (regs35 13 (by decide)).trans ((p34.other 13 (by rw [hr4_34]; decide)).trans ((o33 13 (by decide) (by decide)).trans ((o32 13 (by decide) (by decide)).trans ((o31 13 (by decide) (by decide)).trans ((o30 13 (by decide) (by decide)).trans ((o29 13 (by decide) (by decide)).trans ((o28 13 (by decide) (by decide)).trans ((o27 13 (by decide) (by decide)).trans ((o26 13 (by decide) (by decide)).trans ((o25 13 (by decide) (by decide)).trans ((o24 13 (by decide) (by decide)).trans ((o23 13 (by decide) (by decide)).trans ((o22 13 (by decide) (by decide)).trans v13))))))))))))),
    (regs35 14 (by decide)).trans ((p34.other 14 (by rw [hr4_34]; decide)).trans ((o33 14 (by decide) (by decide)).trans ((o32 14 (by decide) (by decide)).trans ((o31 14 (by decide) (by decide)).trans ((o30 14 (by decide) (by decide)).trans ((o29 14 (by decide) (by decide)).trans ((o28 14 (by decide) (by decide)).trans ((o27 14 (by decide) (by decide)).trans ((o26 14 (by decide) (by decide)).trans ((o25 14 (by decide) (by decide)).trans ((o24 14 (by decide) (by decide)).trans ((o23 14 (by decide) (by decide)).trans ((o22 14 (by decide) (by decide)).trans ((o21 14 (by decide) (by decide)).trans v14)))))))))))))),
    (regs35 15 (by decide)).trans ((p34.other 15 (by rw [hr4_34]; decide)).trans ((o33 15 (by decide) (by decide)).trans ((o32 15 (by decide) (by decide)).trans ((o31 15 (by decide) (by decide)).trans ((o30 15 (by decide) (by decide)).trans ((o29 15 (by decide) (by decide)).trans ((o28 15 (by decide) (by decide)).trans ((o27 15 (by decide) (by decide)).trans ((o26 15 (by decide) (by decide)).trans ((o25 15 (by decide) (by decide)).trans ((o24 15 (by decide) (by decide)).trans ((o23 15 (by decide) (by decide)).trans ((o22 15 (by decide) (by decide)).trans ((o21 15 (by decide) (by decide)).trans ((o20 15 (by decide) (by decide)).trans v15))))))))))))))),
    rfVal35⟩

end Trap
end JobChannel.HTTPS.Agent.Low
