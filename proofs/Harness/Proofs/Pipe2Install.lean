import Harness.Proofs.IoStackCopy

noncomputable section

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
open Device X86Proofs.VM Loop
open Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (cmp64Imm8Step cmpMem64Step load32LowStep store32ImmStep)
open _root_.JobChannel.HTTPS.Agent.Low.Trap (mov64Imm32Step)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)

variable {root ret sp p q : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}

open IoBytes
open Startup Startup.Window
open Transfer (homeOf)
variable {who : Fin 16} {buf : Word} {entry : Nat}

def pipeFlagsOK (v : Word) : Prop := v &&& ~~~(0x80000#64) = 0

private theorem flagTest (o : Ordinary r) (h : Reached r k root 0x202cc7) :
    Retained r k root 0x202cce ∧
      cc (stage r (k+1)) 4 = decide (reg (stage r k) 2 &&& ~~~(0x80000#64) = 0) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x202cce
    (test_r64_imm32_effect_step 0x202cc7 0x48 0xc2 0xfff7ffff (by decide) rfl rfl)
    (test_r64_imm32_effect_exact 0x202cc7 0x48 0xc2 0xfff7ffff (by decide) rfl rfl)
    h.pc b202cc7 rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [cc,(Fetched.result step o).next o]
  exact testFlags_zf e.flags

theorem sysPipe2_einval (o : Ordinary r) (h : Reached r k root 0x202cc0)
    (top : Contains (r.state k).cpu.external (reg (stage r k) 4) ret) (low : ret.toNat < 2^32)
    (bad : ¬ pipeFlagsOK (reg (stage r k) 2)) :
    SyscallResult r k (k+4) root ret (reg (stage r k) 4) 0xffffffffffffffea (fun _ => False) := by
  have a : Changed r k root 0x202cc7 0 0xffffffffffffffea :=
    mov64Imm32Step o h 0x48 0xc0 (by decide) rfl rfl 0xffffffea b202cc0
  obtain ⟨b,z⟩ := flagTest o a.dest
  unfold pipeFlagsOK at bad
  rw [a.other 2 (by decide),decide_eq_false bad] at z
  have c := cond8 o b.dest 4 1 false z b202cce (by decide)
  have st := (a.still.trans b.still).trans c.still
  have retStep := leave o c.dest ((c.regs 4).trans ((b.regs 4).trans (a.other 4 (by decide))))
    (top.move st.frame) low b202cd0
  refine ⟨retStep.dest,retStep.val,?_,?_,.plain (st.trans retStep.still)⟩
  · rw [retStep.other 0 (by decide),c.regs,b.regs,a.val]
  · intro j hj ne
    have j0 : j ≠ 0 := by intro e; subst j; exact absurd hj (by decide)
    rw [retStep.other j ne,c.regs,b.regs,a.other j j0]

def pipeSp (r : KernelRun) (k : Nat) := reg (stage r k) 4 - 48 - 24

structure Pipe2Probe (r : KernelRun) (k l : Nat) (root ret buf : Word) (who : Fin 16) : Prop where
  arg : AtCall r l root 0x205890 0x202cfa (pipeSp r k - 8) (Roles.procAddr who) buf 8 1
  frame : Words (r.state l).cpu.external (reg (stage r k) 4 - 48) (readStack r k ret).tail
  space : Cell (r.state l).cpu.external (pipeSp r k - 8 - 8)
  proc : reg (stage r l) 14 = Roles.procAddr who
  ufds : reg (stage r l) 3 = buf
  flag : reg (stage r l) 15 = reg (stage r k) 2
  bp : reg (stage r l) 5 = reg (stage r k) 4 - 8
  flow : Flow r k l (StackPart (reg (stage r k) 4))

theorem sysPipe2_to_probe (o : Ordinary r) (a : Entering r k root 0x202cc0 ret 6)
    (ok : pipeFlagsOK (reg (stage r k) 2))
    (di : reg (stage r k) 7 = Roles.procAddr who) (si : reg (stage r k) 6 = buf)
    (room : Space (r.state k).cpu.external (pipeSp r k) 2) :
    Pipe2Probe r k (k+17) root ret buf who := by
  have s0 : Changed r k root 0x202cc7 0 0xffffffffffffffea :=
    mov64Imm32Step o a.dest 0x48 0xc0 (by decide) rfl rfl 0xffffffea b202cc0
  obtain ⟨s1,z⟩ := flagTest o s0.dest
  unfold pipeFlagsOK at ok
  rw [s0.other 2 (by decide),decide_eq_true ok] at z
  have s2 := cond8 o s1.dest 4 1 true z b202cce (by decide)
  have pre : Still r k (k+3) := (s0.still.trans s1.still).trans s2.still
  have keep (j : BitVec 5) (ne : j ≠ 0) : reg (stage r (k+3)) j = reg (stage r k) j :=
    (s2.regs j).trans ((s1.regs j).trans (s0.other j ne))
  have first : Entering r (k+3) root 0x202cd1 ret 6 :=
    ⟨s2.dest,a.stack.still pre (keep 4 (by decide)),a.low⟩
  have f := ioSave o first b202cd1 b202cd2 b202cd5 b202cd7 b202cd9 b202cdb b202cdd
  have saved : Words (r.state (k+10)).cpu.external (reg (stage r k) 4 - 48) (readStack r k ret).tail := by
    have w := f.words
    simp only [readStack,List.tail_cons,keep 4 (by decide),keep 3 (by decide),keep 12 (by decide),
      keep 13 (by decide),keep 14 (by decide),keep 15 (by decide),keep 5 (by decide)] at w
    exact w
  have s3 : Changed r (k+10) root 0x202ce2 4 (reg (stage r (k+10)) 4 - 24) :=
    ioSub8 o f.dest 24 b202cde
  have s4 : Changed r (k+11) root 0x202ce5 15 (reg (stage r (k+11)) 2) :=
    mov64RRStep o s3.dest 0x49 0xd7 (by decide) rfl b202ce2
  have s5 : Changed r (k+12) root 0x202ce8 3 (reg (stage r (k+12)) 6) :=
    mov64RRStep o s4.dest 0x48 0xf3 (by decide) rfl b202ce5
  have s6 : Changed r (k+13) root 0x202ceb 14 (reg (stage r (k+13)) 7) :=
    mov64RRStep o s5.dest 0x49 0xfe (by decide) rfl b202ce8
  have s7 : Changed r (k+14) root 0x202cf0 2 8 :=
    mov32Imm32Step o s6.dest 0xba (by unfold MovImmOpcode; decide) 8 b202ceb
  have s8 : Changed r (k+15) root 0x202cf5 1 1 :=
    mov32Imm32Step o s7.dest 0xb9 (by unfold MovImmOpcode; decide) 1 b202cf0
  have body : Still r (k+10) (k+16) :=
    (((((s3.still.trans s4.still).trans s5.still).trans s6.still).trans s7.still).trans s8.still)
  have pos : reg (stage r (k+16)) 4 = pipeSp r k := by
    rw [s8.other 4 (by decide),s7.other 4 (by decide),s6.other 4 (by decide),s5.other 4 (by decide),
        s4.other 4 (by decide),s3.val,f.pos,keep 4 (by decide)]
    rfl
  have front : Flow r k (k+10) (StackPart (reg (stage r k) 4)) := by
    have fl := f.flow
    rw [keep 4 (by decide)] at fl
    exact (Flow.plain pre).trans fl
  have avail := flowSpace (front.trans (.plain body)) room
  have step : Pushed r (k+16) root 0x205890 (pipeSp r k - 8) 0x202cfa :=
    call o s8.dest (by rw [pos]) avail.fst 0x2b96 b202cf5 (by decide)
  have bd := sub8Bound avail.fst
  have lim := saved.first.lo
  have lhi := saved.first.hi
  have t := a.stack.words.first.lo
  have le : (pipeSp r k).toNat ≤ (reg (stage r k) 4 - 48).toNat := by
    unfold pipeSp
    rw [BitVec.toNat_sub, show (24 : Word).toNat = 24 from rfl]
    omega
  have le' : (reg (stage r k) 4 - 48).toNat ≤ (reg (stage r k) 4).toNat := by
    rw [BitVec.toNat_sub, show (48 : Word).toNat = 48 from rfl]
    omega
  have tail : Flow r (k+10) (k+17) (StackPart (reg (stage r k) 4 - 48)) :=
    (Flow.plain body).trans (Flow.push step (Nat.le_trans bd le))
  have di' : reg (stage r (k+13)) 7 = Roles.procAddr who := by
    rw [s5.other 7 (by decide),s4.other 7 (by decide),s3.other 7 (by decide),
        f.regs 7 (by decide) (by decide),keep 7 (by decide),di]
  have si' : reg (stage r (k+12)) 6 = buf := by
    rw [s4.other 6 (by decide),s3.other 6 (by decide),f.regs 6 (by decide) (by decide),keep 6 (by decide),si]
  refine ⟨⟨step.dest,step.ptr,step.keep avail.fst,step.top,?_,?_,?_,?_⟩,ioWords saved tail,
    step.keep avail.rest.fst,?_,?_,?_,?_,front.trans (ioWiden tail le')⟩
  · rw [step.regs 7 (by decide),s8.other 7 (by decide),s7.other 7 (by decide),s6.other 7 (by decide),di']
  · rw [step.regs 6 (by decide),s8.other 6 (by decide),s7.other 6 (by decide),s6.other 6 (by decide),
        s5.other 6 (by decide),si']
  · rw [step.regs 2 (by decide),s8.other 2 (by decide),s7.val]
  · rw [step.regs 1 (by decide),s8.val]
  · rw [step.regs 14 (by decide),s8.other 14 (by decide),s7.other 14 (by decide),s6.val,di']
  · rw [step.regs 3 (by decide),s8.other 3 (by decide),s7.other 3 (by decide),s6.other 3 (by decide),s5.val,si']
  · rw [step.regs 15 (by decide),s8.other 15 (by decide),s7.other 15 (by decide),s6.other 15 (by decide),
        s5.other 15 (by decide),s4.val,s3.other 2 (by decide),f.regs 2 (by decide) (by decide),keep 2 (by decide)]
  · rw [step.regs 5 (by decide),s8.other 5 (by decide),s7.other 5 (by decide),s6.other 5 (by decide),
        s5.other 5 (by decide),s4.other 5 (by decide),s3.other 5 (by decide),f.bp,keep 4 (by decide)]

theorem sysPipe2_return {v : Word} (o : Ordinary r) (h : Reached r k root 0x202d09)
    (s : reg (stage r k) 4 = pipeSp r entry)
    (saved : Words (r.state k).cpu.external (reg (stage r entry) 4 - 48) (readStack r entry ret).tail)
    (low : ret.toNat < 2^32) (ax : reg (stage r k) 0 = v)
    (flow : Flow r entry k P) :
    SyscallResult r entry (k+8) root ret (reg (stage r entry) 4) v P := by
  have a : Changed r k root 0x202d0d 4 (reg (stage r k) 4 + 24) :=
    add64Imm8Step o h 0x48 0xc4 24 (by decide) rfl rfl b202d09
  have pos : reg (stage r (k+1)) 4 = reg (stage r entry) 4 - 48 := by
    rw [a.val,s,pipeSp,BitVec.sub_add_cancel]
  have done := ioRestore o a.dest pos (saved.above (.plain a.below)) low b202d0d b202d0e b202d10
    b202d12 b202d14 b202d16 b202d17
  rw [a.other 0 (by decide),ax] at done
  exact ioRebase done (flow.trans (.plain a.still))

namespace Transfer
open _root_.JobChannel.Harness (chunkMax)
variable {live : Present} {n : Nat}

theorem pipeProbeReturn (o : Ordinary r)
    (h : AtCall r k root 0x205890 0x202cfa sp (Roles.procAddr who) buf (num n) 1)
    (space : Cell (r.state k).cpu.external (sp-8))
    (row : Row who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (span : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ chunkMax) :
    Pipes.Back r k (k+checkCost buf n) root 0x202cfa sp ∧ reg (stage r (k+checkCost buf n)) 0 = 0 ∧
    Flow r k (k+checkCost buf n) (StackPart sp) := by
  exact uaccess_ok_base (write := true) o h (by decide) space row sparse span pos cap

end Transfer
private theorem cmpFdStep {a : Word} (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 1) (imm : BitVec 8)
    (part : Slice p (0x66 :: 0x41 :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm)))
    (eq : am.addr (stage r k) (p + num (5 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 2) :
    Retained r k root (p + num (5 + am.tail.length)) ∧
    flags (stage r (k + 1)) =
      cmpSpec (memLoad (r.state k).cpu.external a 16) (imm.signExtend 16) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at rd ⊢
  have b := rd.busData
  let addr := am.addr (stage r k) (p + num (5 + am.tail.length))
  obtain ⟨t, step, e⟩ := plain h (p + num (5 + am.tail.length))
    (cmp_m16_imm8_rex_effect_step_data p 0x41 (by decide) am hv hx.symm hb.symm imm)
    (cmp_m16_imm8_rex_effect_exact_data p 0x41 (by decide) am hv hx.symm hb.symm imm) ⟨h.pc, b.limit, b⟩ part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [(Fetched.result step o).next o]
  have z : flags t = cmpSpec (memLoad (stage r k).external addr 16) (imm.signExtend 16) := exactFlags e.flags
  change flags t = _
  rw [z, Backed.load (n := 16) b, stage_ram]

theorem sysPipe2_firstScan (o : Ordinary r) {slot : Fin 16} :
    ∀ (n i : Nat) (_hi : i + (n + 1) = 32) (k : Nat),
      Reached r k root 0x202d20 →
      reg (stage r k) 14 = Roles.procAddr slot →
      reg (stage r k) 0 = num i →
      LiveTables (r.state k).cpu.external →
      ∃ l,
        Still r k l ∧
        (∀ j, j ≠ 0 → reg (stage r l) j = reg (stage r k) j) ∧
        ((∃ dst : Fin 32, i ≤ dst.val ∧ fdOfile (r.state k).cpu.external slot dst = 0 ∧
            (∀ j : Fin 32, i ≤ j.val → j.val < dst.val → fdOfile (r.state k).cpu.external slot j ≠ 0) ∧
            Reached r l root 0x202d3c ∧ reg (stage r l) 0 = num dst.val) ∨
         ((∀ j : Fin 32, i ≤ j.val → fdOfile (r.state k).cpu.external slot j ≠ 0) ∧
            Reached r l root 0x202d35)) := by
  intro n
  induction n with
  | zero =>
    intro i hi k h hproc hrax live
    have hilt : i < 32 := by omega
    have hfdB := fdAddr_bounds slot ⟨i, hilt⟩
    have eq0 : (AddrMode.sib 14 (some 0) 2 (.d32 0x308)).addr (stage r k) (0x202d20 + num (5 + 5)) = fdAddr slot ⟨i, hilt⟩ := by
      change reg (stage r k) 14 + (reg (stage r k) 0 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot ⟨i, hilt⟩
      rw [hproc, hrax]; exact fd_sib_addr slot ⟨i, hilt⟩
    obtain ⟨s0, hf0⟩ := cmpFdStep o h (.sib 14 (some 0) 2 (.d32 0x308)) (by decide) rfl rfl 0#8 b202d20 eq0
      (live.backed (by omega) (by omega))
    have hzf1 : cc (stage r (k + 1)) 4 = decide (fdOfile (r.state k).cpu.external slot ⟨i, hilt⟩ = 0) := by
      rw [cc, hf0]; change (cmpSpec (memLoad (r.state k).cpu.external (fdAddr slot ⟨i, hilt⟩) 16) 0#16).ZF = _
      rw [cmpSpec_ZF]; unfold fdOfile
      by_cases hz : (memLoad (r.state k).cpu.external (fdAddr slot ⟨i, hilt⟩) 16).toNat = 0
      · rw [decide_eq_true hz, beq_iff_eq.mpr (BitVec.eq_of_toNat_eq hz)]
      · rw [decide_eq_false hz, beq_eq_false_iff_ne.mpr (fun e => hz (congrArg BitVec.toNat e))]
    have s1 := cond8 o s0.dest 4 0x10 (decide (fdOfile (r.state k).cpu.external slot ⟨i, hilt⟩ = 0)) hzf1 b202d2a (by decide)
    by_cases hz : fdOfile (r.state k).cpu.external slot ⟨i, hilt⟩ = 0
    · have hd2 : Reached r (k + 2) root 0x202d3c := by
        have := s1.dest; rw [decide_eq_true hz] at this; exact this
      refine ⟨k + 2, s0.still.trans s1.still, fun j _ => by rw [s1.regs, s0.regs],
        .inl ⟨⟨i, hilt⟩, Nat.le_refl _, hz, fun j hj0 hj2 => by dsimp at hj2; omega, hd2, by rw [s1.regs, s0.regs, hrax]⟩⟩
    · have hd2 : Reached r (k + 2) root 0x202d2c := by
        have := s1.dest; rw [decide_eq_false hz] at this; exact this
      have s2 := inc64Step o hd2 0x48 0xc0 (by decide) rfl rfl b202d2c
      have hrax3 : reg (stage r (k + 3)) 0 = 32#64 := s2.val.trans (by
        change reg (stage r (k + 2)) 0 + 1 = 32#64; rw [s1.regs, s0.regs, hrax, show i = 31 by omega]; decide)
      obtain ⟨s3, hf3⟩ := cmp64Imm8Step o s2.dest 0x48 0xf8 0x20 (by decide) rfl rfl b202d2f
      have hne4 : cc (stage r (k + 4)) 5 = false := by
        rw [cc, hf3, condHolds_5, cmpSpec_ZF]; change (!(reg (stage r (k + 3)) 0 == 32#64)) = false
        rw [hrax3]; decide
      have s4 := cond8 o s3.dest 5 0xeb false hne4 b202d33 (by decide)
      refine ⟨k + 5, (((s0.still.trans s1.still).trans s2.still).trans s3.still).trans s4.still,
        fun j j0 => by rw [s4.regs, s3.regs, s2.other j j0, s1.regs, s0.regs],
        .inr ⟨fun j hge => by have heq : j = ⟨i, hilt⟩ := Fin.ext (by dsimp; have := j.isLt; omega); rwa [heq], s4.dest⟩⟩
  | succ n ih =>
    intro i hi k h hproc hrax live
    have hilt : i < 32 := by omega
    have hfdB := fdAddr_bounds slot ⟨i, hilt⟩
    have eq0 : (AddrMode.sib 14 (some 0) 2 (.d32 0x308)).addr (stage r k) (0x202d20 + num (5 + 5)) = fdAddr slot ⟨i, hilt⟩ := by
      change reg (stage r k) 14 + (reg (stage r k) 0 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot ⟨i, hilt⟩
      rw [hproc, hrax]; exact fd_sib_addr slot ⟨i, hilt⟩
    obtain ⟨s0, hf0⟩ := cmpFdStep o h (.sib 14 (some 0) 2 (.d32 0x308)) (by decide) rfl rfl 0#8 b202d20 eq0
      (live.backed (by omega) (by omega))
    have hzf1 : cc (stage r (k + 1)) 4 = decide (fdOfile (r.state k).cpu.external slot ⟨i, hilt⟩ = 0) := by
      rw [cc, hf0]; change (cmpSpec (memLoad (r.state k).cpu.external (fdAddr slot ⟨i, hilt⟩) 16) 0#16).ZF = _
      rw [cmpSpec_ZF]; unfold fdOfile
      by_cases hz : (memLoad (r.state k).cpu.external (fdAddr slot ⟨i, hilt⟩) 16).toNat = 0
      · rw [decide_eq_true hz, beq_iff_eq.mpr (BitVec.eq_of_toNat_eq hz)]
      · rw [decide_eq_false hz, beq_eq_false_iff_ne.mpr (fun e => hz (congrArg BitVec.toNat e))]
    have s1 := cond8 o s0.dest 4 0x10 (decide (fdOfile (r.state k).cpu.external slot ⟨i, hilt⟩ = 0)) hzf1 b202d2a (by decide)
    by_cases hz : fdOfile (r.state k).cpu.external slot ⟨i, hilt⟩ = 0
    · have hd2 : Reached r (k + 2) root 0x202d3c := by
        have := s1.dest; rw [decide_eq_true hz] at this; exact this
      refine ⟨k + 2, s0.still.trans s1.still, fun j _ => by rw [s1.regs, s0.regs],
        .inl ⟨⟨i, hilt⟩, Nat.le_refl _, hz, fun j hj0 hj2 => by dsimp at hj2; omega, hd2, by rw [s1.regs, s0.regs, hrax]⟩⟩
    · have hd2 : Reached r (k + 2) root 0x202d2c := by
        have := s1.dest; rw [decide_eq_false hz] at this; exact this
      have s2 := inc64Step o hd2 0x48 0xc0 (by decide) rfl rfl b202d2c
      have hrax3 : reg (stage r (k + 3)) 0 = num (i + 1) := s2.val.trans (by
        change reg (stage r (k + 2)) 0 + 1 = num (i + 1); rw [s1.regs, s0.regs, hrax]
        apply BitVec.eq_of_toNat_eq; unfold num
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : Word).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
      obtain ⟨s3, hf3⟩ := cmp64Imm8Step o s2.dest 0x48 0xf8 0x20 (by decide) rfl rfl b202d2f
      have hne4 : cc (stage r (k + 4)) 5 = true := by
        rw [cc, hf3, condHolds_5, cmpSpec_ZF]; change (!(reg (stage r (k + 3)) 0 == 32#64)) = true
        rw [hrax3]
        rw [beq_eq_false_iff_ne.mpr (fun e => by
          have := congrArg BitVec.toNat e; unfold num at this
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          change i + 1 = 32 at this; omega)]; rfl
      have s4 := cond8 o s3.dest 5 0xeb true hne4 b202d33 (by decide)
      have st05 : Still r k (k + 5) := (((s0.still.trans s1.still).trans s2.still).trans s3.still).trans s4.still
      obtain ⟨l, stL, hkeepL, hresL⟩ := ih (i + 1) (by omega) (k + 5) s4.dest
        (by rw [s4.regs, s3.regs, s2.other 14 (by decide), s1.regs, s0.regs, hproc])
        (by rw [s4.regs, s3.regs, hrax3])
        (live.flow (P := fun _ => False) (.plain st05))
      refine ⟨l, st05.trans stL, fun j j0 => by rw [hkeepL j j0, s4.regs, s3.regs, s2.other j j0, s1.regs, s0.regs], ?_⟩
      rcases hresL with ⟨dst, hge, hdstZ, hmin, hreach, hraxL⟩ | ⟨hnone, hreach⟩
      · left
        refine ⟨dst, by omega, (fdReadPreserved_still st05 slot dst).1 ▸ hdstZ, ?_, hreach, hraxL⟩
        intro j hj0 hj2
        by_cases heq : j.val = i
        · have hj : j = ⟨i, hilt⟩ := Fin.ext heq; rwa [hj]
        · exact (fdReadPreserved_still st05 slot j).1 ▸ hmin j (by omega) hj2
      · right
        refine ⟨fun j hge => ?_, hreach⟩
        by_cases heq : j.val = i
        · have hj : j = ⟨i, hilt⟩ := Fin.ext heq; rwa [hj]
        · exact (fdReadPreserved_still st05 slot j).1 ▸ hnone j (by omega)

theorem sysPipe2_secondScan (o : Ordinary r) {slot : Fin 16} :
    ∀ (n i : Nat) (_hi : i + (n + 1) = 32) (k : Nat),
      Reached r k root 0x202d60 →
      reg (stage r k) 14 = Roles.procAddr slot →
      reg (stage r k) 1 = num i →
      LiveTables (r.state k).cpu.external →
      ∃ l,
        Still r k l ∧
        (∀ j, j ≠ 1 → reg (stage r l) j = reg (stage r k) j) ∧
        ((∃ dst : Fin 32, i ≤ dst.val ∧ fdOfile (r.state k).cpu.external slot dst = 0 ∧
            (∀ j : Fin 32, i ≤ j.val → j.val < dst.val → fdOfile (r.state k).cpu.external slot j ≠ 0) ∧
            Reached r l root 0x202d76 ∧ reg (stage r l) 1 = num dst.val) ∨
         ((∀ j : Fin 32, i ≤ j.val → fdOfile (r.state k).cpu.external slot j ≠ 0) ∧
            Reached r l root 0x202d74)) := by
  intro n
  induction n with
  | zero =>
    intro i hi k h hproc hrcx live
    have hilt : i < 32 := by omega
    have hfdB := fdAddr_bounds slot ⟨i, hilt⟩
    have eq0 : (AddrMode.sib 14 (some 1) 2 (.d32 0x308)).addr (stage r k) (0x202d60 + num (5 + 5)) = fdAddr slot ⟨i, hilt⟩ := by
      change reg (stage r k) 14 + (reg (stage r k) 1 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot ⟨i, hilt⟩
      rw [hproc, hrcx]; exact fd_sib_addr slot ⟨i, hilt⟩
    obtain ⟨s0, hf0⟩ := cmpFdStep o h (.sib 14 (some 1) 2 (.d32 0x308)) (by decide) rfl rfl 0#8 b202d60 eq0
      (live.backed (by omega) (by omega))
    have hzf1 : cc (stage r (k + 1)) 4 = decide (fdOfile (r.state k).cpu.external slot ⟨i, hilt⟩ = 0) := by
      rw [cc, hf0]; change (cmpSpec (memLoad (r.state k).cpu.external (fdAddr slot ⟨i, hilt⟩) 16) 0#16).ZF = _
      rw [cmpSpec_ZF]; unfold fdOfile
      by_cases hz : (memLoad (r.state k).cpu.external (fdAddr slot ⟨i, hilt⟩) 16).toNat = 0
      · rw [decide_eq_true hz, beq_iff_eq.mpr (BitVec.eq_of_toNat_eq hz)]
      · rw [decide_eq_false hz, beq_eq_false_iff_ne.mpr (fun e => hz (congrArg BitVec.toNat e))]
    have s1 := cond8 o s0.dest 4 0x0a (decide (fdOfile (r.state k).cpu.external slot ⟨i, hilt⟩ = 0)) hzf1 b202d6a (by decide)
    by_cases hz : fdOfile (r.state k).cpu.external slot ⟨i, hilt⟩ = 0
    · have hd2 : Reached r (k + 2) root 0x202d76 := by
        have := s1.dest; rw [decide_eq_true hz] at this; exact this
      refine ⟨k + 2, s0.still.trans s1.still, fun j _ => by rw [s1.regs, s0.regs],
        .inl ⟨⟨i, hilt⟩, Nat.le_refl _, hz, fun j hj1 hj2 => by dsimp at hj2; omega, hd2, by rw [s1.regs, s0.regs, hrcx]⟩⟩
    · have hd2 : Reached r (k + 2) root 0x202d6c := by
        have := s1.dest; rw [decide_eq_false hz] at this; exact this
      have s2 := inc64Step o hd2 0x48 0xc1 (by decide) rfl rfl b202d6c
      have hrcx3 : reg (stage r (k + 3)) 1 = 32#64 := s2.val.trans (by
        change reg (stage r (k + 2)) 1 + 1 = 32#64; rw [s1.regs, s0.regs, hrcx, show i = 31 by omega]; decide)
      obtain ⟨s3, hf3⟩ := cmp32Imm8Step o s2.dest 0xf9 0x20 rfl rfl b202d6f
      have hne4 : cc (stage r (k + 4)) 5 = false := by
        rw [cc, hf3, condHolds_5, cmpSpec_ZF]; change (!(lo (stage r (k + 3)) 1 == 32#32)) = false
        unfold lo; rw [hrcx3]; decide
      have s4 := cond8 o s3.dest 5 0xec false hne4 b202d72 (by decide)
      refine ⟨k + 5, (((s0.still.trans s1.still).trans s2.still).trans s3.still).trans s4.still,
        fun j j1 => by rw [s4.regs, s3.regs, s2.other j j1, s1.regs, s0.regs],
        .inr ⟨fun j hge => by have heq : j = ⟨i, hilt⟩ := Fin.ext (by dsimp; have := j.isLt; omega); rwa [heq], s4.dest⟩⟩
  | succ n ih =>
    intro i hi k h hproc hrcx live
    have hilt : i < 32 := by omega
    have hfdB := fdAddr_bounds slot ⟨i, hilt⟩
    have eq0 : (AddrMode.sib 14 (some 1) 2 (.d32 0x308)).addr (stage r k) (0x202d60 + num (5 + 5)) = fdAddr slot ⟨i, hilt⟩ := by
      change reg (stage r k) 14 + (reg (stage r k) 1 <<< 2) + (0x308#32).signExtend 64 = fdAddr slot ⟨i, hilt⟩
      rw [hproc, hrcx]; exact fd_sib_addr slot ⟨i, hilt⟩
    obtain ⟨s0, hf0⟩ := cmpFdStep o h (.sib 14 (some 1) 2 (.d32 0x308)) (by decide) rfl rfl 0#8 b202d60 eq0
      (live.backed (by omega) (by omega))
    have hzf1 : cc (stage r (k + 1)) 4 = decide (fdOfile (r.state k).cpu.external slot ⟨i, hilt⟩ = 0) := by
      rw [cc, hf0]; change (cmpSpec (memLoad (r.state k).cpu.external (fdAddr slot ⟨i, hilt⟩) 16) 0#16).ZF = _
      rw [cmpSpec_ZF]; unfold fdOfile
      by_cases hz : (memLoad (r.state k).cpu.external (fdAddr slot ⟨i, hilt⟩) 16).toNat = 0
      · rw [decide_eq_true hz, beq_iff_eq.mpr (BitVec.eq_of_toNat_eq hz)]
      · rw [decide_eq_false hz, beq_eq_false_iff_ne.mpr (fun e => hz (congrArg BitVec.toNat e))]
    have s1 := cond8 o s0.dest 4 0x0a (decide (fdOfile (r.state k).cpu.external slot ⟨i, hilt⟩ = 0)) hzf1 b202d6a (by decide)
    by_cases hz : fdOfile (r.state k).cpu.external slot ⟨i, hilt⟩ = 0
    · have hd2 : Reached r (k + 2) root 0x202d76 := by
        have := s1.dest; rw [decide_eq_true hz] at this; exact this
      refine ⟨k + 2, s0.still.trans s1.still, fun j _ => by rw [s1.regs, s0.regs],
        .inl ⟨⟨i, hilt⟩, Nat.le_refl _, hz, fun j hj1 hj2 => by dsimp at hj2; omega, hd2, by rw [s1.regs, s0.regs, hrcx]⟩⟩
    · have hd2 : Reached r (k + 2) root 0x202d6c := by
        have := s1.dest; rw [decide_eq_false hz] at this; exact this
      have s2 := inc64Step o hd2 0x48 0xc1 (by decide) rfl rfl b202d6c
      have hrcx3 : reg (stage r (k + 3)) 1 = num (i + 1) := s2.val.trans (by
        change reg (stage r (k + 2)) 1 + 1 = num (i + 1); rw [s1.regs, s0.regs, hrcx]
        apply BitVec.eq_of_toNat_eq; unfold num
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (1 : Word).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
      obtain ⟨s3, hf3⟩ := cmp32Imm8Step o s2.dest 0xf9 0x20 rfl rfl b202d6f
      have hne4 : cc (stage r (k + 4)) 5 = true := by
        rw [cc, hf3, condHolds_5, cmpSpec_ZF]; change (!(lo (stage r (k + 3)) 1 == 32#32)) = true
        unfold lo; rw [hrcx3]
        rw [beq_eq_false_iff_ne.mpr (fun e => by
          have := congrArg BitVec.toNat e; unfold num at this
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
          change i + 1 = 32 at this; omega)]; rfl
      have s4 := cond8 o s3.dest 5 0xec true hne4 b202d72 (by decide)
      have st05 : Still r k (k + 5) := (((s0.still.trans s1.still).trans s2.still).trans s3.still).trans s4.still
      obtain ⟨l, stL, hkeepL, hresL⟩ := ih (i + 1) (by omega) (k + 5) s4.dest
        (by rw [s4.regs, s3.regs, s2.other 14 (by decide), s1.regs, s0.regs, hproc])
        (by rw [s4.regs, s3.regs, hrcx3])
        (live.flow (P := fun _ => False) (.plain st05))
      refine ⟨l, st05.trans stL, fun j j1 => by rw [hkeepL j j1, s4.regs, s3.regs, s2.other j j1, s1.regs, s0.regs], ?_⟩
      rcases hresL with ⟨dst, hge, hdstZ, hmin, hreach, hrcxL⟩ | ⟨hnone, hreach⟩
      · left
        refine ⟨dst, by omega, (fdReadPreserved_still st05 slot dst).1 ▸ hdstZ, ?_, hreach, hrcxL⟩
        intro j hj1 hj2
        by_cases heq : j.val = i
        · have hj : j = ⟨i, hilt⟩ := Fin.ext heq; rwa [hj]
        · exact (fdReadPreserved_still st05 slot j).1 ▸ hmin j (by omega) hj2
      · right
        refine ⟨fun j hge => ?_, hreach⟩
        by_cases heq : j.val = i
        · have hj : j = ⟨i, hilt⟩ := Fin.ext heq; rwa [hj]
        · exact (fdReadPreserved_still st05 slot j).1 ▸ hnone j (by omega)

variable {live : Present}

structure Pipe2State (r : KernelRun) (k l : Nat) (root ret buf pc : Word) (who : Fin 16) : Prop where
  dest : Reached r l root pc
  frame : Words (r.state l).cpu.external (reg (stage r k) 4 - 48) (readStack r k ret).tail
  proc : reg (stage r l) 14 = Roles.procAddr who
  ufds : reg (stage r l) 3 = buf
  flag : reg (stage r l) 15 = reg (stage r k) 2
  bp : reg (stage r l) 5 = reg (stage r k) 4 - 8
  ptr : reg (stage r l) 4 = pipeSp r k
  flow : Flow r k l (StackPart (reg (stage r k) 4))

theorem sysPipe2_valid_pointer (o : Ordinary r) (a : Entering r k root 0x202cc0 ret 6)
    (ok : pipeFlagsOK (reg (stage r k) 2))
    (di : reg (stage r k) 7 = Roles.procAddr who) (si : reg (stage r k) 6 = buf)
    (room : Space (r.state k).cpu.external (pipeSp r k) 2)
    (row : Transfer.Row who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (span : Span live buf.toNat 8) :
    ∃ l, Pipe2State r k l root ret buf 0x202d20 who ∧ reg (stage r l) 0 = 0 := by
  have f := sysPipe2_to_probe o a ok di si room
  have hi := a.stack.words.first.hi
  obtain ⟨back,ans,fl⟩ := Transfer.pipeProbeReturn o f.arg f.space
    (row.move (Transfer.stackStatic f.flow).frame)
    (Transfer.keptTables (Transfer.stackHigh f.flow (by omega)).ram sparse) span (by decide) (by decide)
  let j := k+17+Transfer.checkCost buf 8
  have s0 : Changed r j root 0x202cfd 1 (reg (stage r j) 0) :=
    mov64RRStep o back.dest 0x48 0xc1 (by decide) rfl b202cfa
  have s1 : Changed r (j+1) root 0x202d04 0 0xfffffffffffffff2 :=
    mov64Imm32Step o s0.dest 0x48 0xc0 (by decide) rfl rfl 0xfffffff2 b202cfd
  obtain ⟨s2,z,_⟩ := test64SelfStep o s1.dest 0x48 0xc9 (by decide) rfl rfl b202d04
  have yes : cc (stage r (j+3)) 4 = true := by
    rw [z]
    change decide (reg (stage r (j+2)) 1 = 0) = true
    rw [s1.other 1 (by decide),s0.val,ans]
    decide
  have s3 := cond8 o s2.dest 4 15 true yes b202d07 (by decide)
  have s4 : Changed r (j+4) root 0x202d1a 0 0 := xor32SelfStep o s3.dest 0xc0 rfl rfl b202d18
  have s5 := Transfer.alignCheck o s4.dest b202d1a
  have tail : Still r j (j+6) := (((s0.still.trans s1.still).trans s2.still).trans s3.still).trans
    (s4.still.trans s5.still)
  have pos := back.ptr
  rw [BitVec.sub_add_cancel] at pos
  have lo := a.stack.words.first.lo
  have le : (pipeSp r k - 8).toNat ≤ (reg (stage r k) 4 - 48).toNat := by
    have bd := sub8Bound room.fst
    unfold pipeSp at bd
    simp only [BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl,
      show (24 : Word).toNat = 24 from rfl] at bd
    unfold pipeSp
    simp only [BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl,show (24 : Word).toNat = 24 from rfl,
      show (8 : Word).toNat = 8 from rfl]
    omega
  have le' : (reg (stage r k) 4 - 48).toNat ≤ (reg (stage r k) 4).toNat := by
    rw [BitVec.toNat_sub, show (48 : Word).toNat = 48 from rfl]
    omega
  have mid := (ioWiden fl le).trans (.plain tail)
  have keep (i : BitVec 5) (ne : i ≠ 0) (ne' : i ≠ 1) :
      reg (stage r (j+6)) i = reg (stage r j) i := by
    rw [s5.regs,s4.other i ne,s3.regs,s2.regs,s1.other i ne,s0.other i ne']
  refine ⟨j+6,⟨s5.dest,ioWords f.frame mid,?_,?_,?_,?_,(keep 4 (by decide) (by decide)).trans pos,
    f.flow.trans (ioWiden mid le')⟩,(s5.regs 0).trans s4.val⟩
  · exact (keep 14 (by decide) (by decide)).trans ((back.keep 14 (by decide) (by decide)).trans f.proc)
  · exact (keep 3 (by decide) (by decide)).trans ((back.keep 3 (by decide) (by decide)).trans f.ufds)
  · exact (keep 15 (by decide) (by decide)).trans ((back.keep 15 (by decide) (by decide)).trans f.flag)
  · exact (keep 5 (by decide) (by decide)).trans ((back.keep 5 (by decide) (by decide)).trans f.bp)

private theorem advancePipe2 {u : Nat} (a : Pipe2State r entry k root ret buf p who)
    (h : Reached r u root q) (st : Still r k u)
    (keep : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 12 → reg (stage r u) j = reg (stage r k) j) :
    Pipe2State r entry u root ret buf q who :=
  ⟨h,a.frame.above (.plain st.frame),(keep 14 (by decide) (by decide) (by decide)).trans a.proc,
    (keep 3 (by decide) (by decide) (by decide)).trans a.ufds,
    (keep 15 (by decide) (by decide) (by decide)).trans a.flag,
    (keep 5 (by decide) (by decide) (by decide)).trans a.bp,
    (keep 4 (by decide) (by decide) (by decide)).trans a.ptr,a.flow.trans (.plain st)⟩

private theorem fdSign (j : Fin 32) : (num j.val).msb = false := by
  have := j.isLt
  rw [BitVec.msb_eq_decide,num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact decide_eq_false (by omega)

private theorem alignScan (o : Ordinary r) (h : Reached r k root 0x202d52) :
    Retained r k root 0x202d60 := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x202d60
    (nop_m_effect_step 0x202d52 [0x66,0x66,0x66,0x66,0x66,0x2e] (by decide) (by decide)
      (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    (nop_m_effect_exact 0x202d52 [0x66,0x66,0x66,0x66,0x66,0x2e] (by decide) (by decide)
      (.sib 0 (some 0) 0 (.d32 0)) (by decide) rfl rfl)
    h.pc b202d52 rfl rfl
  exact Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl)

private theorem missingSecond (o : Ordinary r) (a : Pipe2State r entry k root ret buf 0x202d79 who)
    (ax : reg (stage r k) 12 = 0xffffffffffffffe8) (low : ret.toNat < 2^32) :
    ∃ l, SyscallResult r entry l root ret (reg (stage r entry) 4) 0xffffffffffffffe8
      (StackPart (reg (stage r entry) 4)) := by
  obtain ⟨s0,_,sf⟩ := test64SelfStep o a.dest 0x4d 0xe4 (by decide) rfl rfl b202d79
  have c : cc (stage r (k+1)) 8 = true := by
    rw [sf]
    change (reg (stage r k) 12).msb = true
    rw [ax]
    rfl
  have s1 := cond8 o s0.dest 8 0x6a true c b202d7c (by decide)
  have s2 : Changed r (k+2) root 0x202deb 0 (reg (stage r (k+2)) 12) :=
    mov64RRStep o s1.dest 0x4c 0xe0 (by decide) rfl b202de8
  have s3 := jump32 o s2.dest 0xffffff19 b202deb (by decide)
  have st := ((s0.still.trans s1.still).trans s2.still).trans s3.still
  refine ⟨_,sysPipe2_return o s3.dest ?_ (a.frame.above (.plain st.frame)) low ?_ (a.flow.trans (.plain st))⟩
  · rw [s3.regs,s2.other 4 (by decide),s1.regs,s0.regs,a.ptr]
  · rw [s3.regs,s2.val,s1.regs,s0.regs,ax]

def TwoFds (m : Ram) (slot : Fin 16) : Prop :=
  ∃ a b : Fin 32, a.val < b.val ∧ fdOfile m slot a = 0 ∧ fdOfile m slot b = 0

structure SelectedFds (r : KernelRun) (k l : Nat) (root ret buf : Word) (who : Fin 16)
    (a b : Fin 32) : Prop extends Pipe2State r k l root ret buf 0x202d7e who where
  first : reg (stage r l) 0 = num a.val
  second : reg (stage r l) 12 = num b.val
  ordered : a.val < b.val
  vacantA : fdOfile (r.state k).cpu.external who a = 0
  vacantB : fdOfile (r.state k).cpu.external who b = 0
  leastA : ∀ j : Fin 32, j.val < a.val → fdOfile (r.state k).cpu.external who j ≠ 0
  leastB : ∀ j : Fin 32, a.val < j.val → j.val < b.val → fdOfile (r.state k).cpu.external who j ≠ 0

def PipeSelection (r : KernelRun) (entry : Nat) (root ret buf : Word) (who : Fin 16) :=
  (∃ l a b, SelectedFds r entry l root ret buf who a b) ∨
  (¬ TwoFds (r.state entry).cpu.external who ∧
    ∃ l, SyscallResult r entry l root ret (reg (stage r entry) 4) 0xffffffffffffffe8 (StackPart (reg (stage r entry) 4)))

private theorem noPair {m : Ram} {a : Fin 32}
    (before : ∀ j : Fin 32, j.val < a.val → fdOfile m who j ≠ 0)
    (after : ∀ j : Fin 32, a.val < j.val → fdOfile m who j ≠ 0) :
    ¬ TwoFds m who := by
  rintro ⟨x,y,lt,hx,hy⟩
  by_cases cmp : x.val < a.val
  · exact before x cmp hx
  · exact after y (by omega) hy

private theorem secondSlot (o : Ordinary r) (s : Pipe2State r entry k root ret buf 0x202d3c who)
    (low : ret.toNat < 2^32) (tables : LiveTables (r.state entry).cpu.external)
    (a : Fin 32) (ax : reg (stage r k) 0 = num a.val)
    (vacant : fdOfile (r.state entry).cpu.external who a = 0)
    (least : ∀ j : Fin 32, j.val < a.val → fdOfile (r.state entry).cpu.external who j ≠ 0) :
    PipeSelection r entry root ret buf who := by
  obtain ⟨s0,_,sf⟩ := test64SelfStep o s.dest 0x48 0xc0 (by decide) rfl rfl b202d3c
  have sign : cc (stage r (k+1)) 8 = false := sf.trans ((congrArg BitVec.msb ax).trans (fdSign a))
  have s1 := cond8 o s0.dest 8 0xc8 false sign b202d3f (by decide)
  have s2 : Changed r (k+2) root 0x202d44 1 (((reg (stage r (k+2)) 0 + 1).setWidth 32).setWidth 64) :=
    lea32Step o s1.dest 1 (.base 0 (.d8 1)) (by decide) rfl rfl b202d41
  have s3 : Changed r (k+3) root 0x202d4b 12 0xffffffffffffffe8 :=
    mov64Imm32Step o s2.dest 0x49 0xc4 (by decide) rfl rfl 0xffffffe8 b202d44
  have ha := a.isLt
  have ax2 : reg (stage r (k+2)) 0 + 1 = num (a.val+1) := by
    rw [s1.regs,s0.regs,ax]
    exact num_add _ 1
  have zx : ((num (a.val+1)).setWidth 32).setWidth 64 = num (a.val+1) := by
    apply BitVec.eq_of_toNat_eq
    rw [num,BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  have cx : reg (stage r (k+4)) 1 = num (a.val+1) := by
    rw [s3.other 1 (by decide),s2.val,ax2,zx]
  obtain ⟨s4,fc⟩ := cmp32Imm8Step o s3.dest 0xf9 31 rfl rfl b202d4b
  have cmp : cc (stage r (k+5)) 7 = decide (31 < a.val+1) := by
    rw [cc,fc,cmpSpec_ja]
    change decide (31 < ((reg (stage r (k+4)) 1).setWidth 32).toNat) = _
    rw [cx,num,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have s5 := cond8 o s4.dest 7 0x29 _ cmp b202d4e (by decide)
  have st : Still r k (k+6) := (((s0.still.trans s1.still).trans s2.still).trans s3.still).trans
    (s4.still.trans s5.still)
  have keep (j : BitVec 5) (j1 : j ≠ 1) (j12 : j ≠ 12) : reg (stage r (k+6)) j = reg (stage r k) j := by
    rw [s5.regs,s4.regs,s3.other j j12,s2.other j j1,s1.regs,s0.regs]
  have loc := s5.dest
  have err : reg (stage r (k+6)) 12 = 0xffffffffffffffe8 := by rw [s5.regs,s4.regs,s3.val]
  by_cases last : 31 < a.val+1
  · rw [decide_eq_true last] at loc
    exact Or.inr ⟨noPair least (fun j hj => by have := j.isLt; omega),
      missingSecond o (advancePipe2 s loc st (fun j _ => keep j)) err low⟩
  rw [decide_eq_false last] at loc
  have s6 : Changed r (k+6) root 0x202d52 1 (((reg (stage r (k+6)) 1).setWidth 32).setWidth 64) :=
    mov32RRStep o loc 0xc9 rfl b202d50
  have s7 := alignScan o s6.dest
  have start := advancePipe2 s s7.dest (st.trans (s6.still.trans s7.still)) (fun j _ j1 j12 => by
    rw [s7.regs,s6.other j j1,keep j j1 j12])
  have cx' : reg (stage r (k+8)) 1 = num (a.val+1) := by
    rw [s7.regs,s6.val,s5.regs,s4.regs,cx,zx]
  obtain ⟨l,scan,held,result⟩ := sysPipe2_secondScan o (30-a.val) (a.val+1) (by omega) _
    start.dest start.proc cx' (tables.flow start.flow)
  have same (j : Fin 32) := (fdReadPreserved_stack start.flow who j).1
  rcases result with ⟨b,lt,empty,minimal,done,idx⟩ | ⟨full,done⟩
  · have m : Changed r l root 0x202d79 12 (reg (stage r l) 1) :=
      mov64RRStep o done 0x49 0xcc (by decide) rfl b202d76
    obtain ⟨t,_,fs⟩ := test64SelfStep o m.dest 0x4d 0xe4 (by decide) rfl rfl b202d79
    have sg : cc (stage r (l+2)) 8 = false :=
      fs.trans ((congrArg BitVec.msb (m.val.trans idx)).trans (fdSign b))
    have jmp := cond8 o t.dest 8 0x6a false sg b202d7c (by decide)
    have final := advancePipe2 start jmp.dest (scan.trans ((m.still.trans t.still).trans jmp.still))
      (fun j _ j1 j12 => by rw [jmp.regs,t.regs,m.other j j12,held j j1])
    refine Or.inl ⟨_,a,b,final,?_,?_,lt,vacant,(same b).symm.trans empty,least,?_⟩
    · rw [jmp.regs,t.regs,m.other 0 (by decide),held 0 (by decide),s7.regs,s6.other 0 (by decide),
        keep 0 (by decide) (by decide),ax]
    · rw [jmp.regs,t.regs,m.val,idx]
    · intro j lo hi
      rw [←same]
      exact minimal j lo hi
  · have jmp := jump8 o done 3 b202d74 (by decide)
    have final := advancePipe2 start jmp.dest (scan.trans jmp.still)
      (fun j _ j1 _ => (jmp.regs j).trans (held j j1))
    refine Or.inr ⟨noPair least ?_,missingSecond o final ?_ low⟩
    · intro j lo
      rw [←same]
      exact full j lo
    · rw [jmp.regs,held 12 (by decide),s7.regs,s6.other 12 (by decide),err]

theorem sysPipe2_select (o : Ordinary r) (a : Entering r k root 0x202cc0 ret 6)
    (ok : pipeFlagsOK (reg (stage r k) 2))
    (di : reg (stage r k) 7 = Roles.procAddr who) (si : reg (stage r k) 6 = buf)
    (room : Space (r.state k).cpu.external (pipeSp r k) 2)
    (row : Transfer.Row who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (span : Span live buf.toNat 8) (tables : LiveTables (r.state k).cpu.external) :
    PipeSelection r k root ret buf who := by
  obtain ⟨j,s,ax⟩ := sysPipe2_valid_pointer o a ok di si room row sparse span
  obtain ⟨l,st,keep,res⟩ := sysPipe2_firstScan o 31 0 rfl j s.dest s.proc ax (tables.flow s.flow)
  have same (i : Fin 32) := (fdReadPreserved_stack s.flow who i).1
  rcases res with ⟨i,_,vacant,least,h,idx⟩ | ⟨full,h⟩
  · refine secondSlot o (advancePipe2 s h st (fun j j0 _ _ => keep j j0)) a.low tables i idx
      ((same i).symm.trans vacant) ?_
    intro u lt
    rw [←same]
    exact least u (Nat.zero_le _) lt
  · have m : Changed r l root 0x202d3c 0 0xffffffffffffffe8 :=
      mov64Imm32Step o h 0x48 0xc0 (by decide) rfl rfl 0xffffffe8 b202d35
    obtain ⟨t,_,sf⟩ := test64SelfStep o m.dest 0x48 0xc0 (by decide) rfl rfl b202d3c
    have sg : cc (stage r (l+2)) 8 = true := sf.trans (congrArg BitVec.msb m.val)
    have end0 := cond8 o t.dest 8 0xc8 true sg b202d3f (by decide)
    have f := advancePipe2 s end0.dest (st.trans ((m.still.trans t.still).trans end0.still))
      (fun u ne _ _ => by rw [end0.regs,t.regs,m.other u ne,keep u ne])
    refine Or.inr ⟨?_,_,sysPipe2_return o f.dest f.ptr f.frame a.low ?_ f.flow⟩
    · rintro ⟨u,_,_,empty,_⟩
      exact full u (Nat.zero_le _) ((same u).trans empty)
    · rw [end0.regs,t.regs,m.val]

structure CreateCall (r : KernelRun) (k l : Nat) (root ret buf : Word) (who : Fin 16)
    (a b : Fin 32) : Prop where
  dest : Reached r l root 0x2023c0
  ptr : reg (stage r l) 4 = pipeSp r k - 8
  top : Contains (r.state l).cpu.external (pipeSp r k - 8) 0x202d8e
  frame : Words (r.state l).cpu.external (reg (stage r k) 4 - 48) (readStack r k ret).tail
  rd : reg (stage r l) 7 = reg (stage r k) 4 - 56
  wr : reg (stage r l) 6 = reg (stage r k) 4 - 52
  first : reg (stage r l) 13 = num a.val
  second : reg (stage r l) 12 = num b.val
  proc : reg (stage r l) 14 = Roles.procAddr who
  flag : reg (stage r l) 15 = reg (stage r k) 2
  ufds : reg (stage r l) 3 = buf
  bp : reg (stage r l) 5 = reg (stage r k) 4 - 8
  flow : Flow r k l (StackPart (reg (stage r k) 4))

private theorem pipeReadAddr (sp : Word) : sp - 8 + 0xffffffffffffffd0 = sp - 56 := by
  simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  exact congrArg (sp + ·) (by decide)

theorem sysPipe2_to_create {a b : Fin 32} (o : Ordinary r)
    (s : SelectedFds r entry k root ret buf who a b)
    (room : Space (r.state entry).cpu.external (pipeSp r entry) 2)
    (top : Cell (r.state entry).cpu.external (reg (stage r entry) 4)) :
    CreateCall r entry (k+4) root ret buf who a b := by
  have h : Changed r k root 0x202d81 13 (reg (stage r k) 0) :=
    mov64RRStep o s.dest 0x49 0xc5 (by decide) rfl b202d7e
  have u : Changed r (k+1) root 0x202d85 7 (reg (stage r (k+1)) 5 + 0xffffffffffffffd0) :=
    lea64Step o h.dest 0x48 (by decide) 7 (.base 5 (.d8 0xd0)) (by decide) rfl rfl b202d81
  have v : Changed r (k+2) root 0x202d89 6 (reg (stage r (k+2)) 5 + 0xffffffffffffffd4) :=
    lea64Step o u.dest 0x48 (by decide) 6 (.base 5 (.d8 0xd4)) (by decide) rfl rfl b202d85
  have st := (h.still.trans u.still).trans v.still
  have avail := (s.flow.trans (.plain st)).cell room.fst
  have step : Pushed r (k+3) root 0x2023c0 (pipeSp r entry - 8) 0x202d8e :=
    call o v.dest (by rw [v.other 4 (by decide),u.other 4 (by decide),h.other 4 (by decide),s.ptr])
      avail 0xfffff632 b202d89 (by decide)
  have lo := top.lo
  have le : (pipeSp r entry).toNat ≤ (reg (stage r entry) 4 - 48).toNat := by
    unfold pipeSp
    simp only [BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl,show (24 : Word).toNat = 24 from rfl]
    omega
  have le' : (reg (stage r entry) 4 - 48).toNat ≤ (reg (stage r entry) 4).toNat := by
    rw [BitVec.toNat_sub, show (48 : Word).toNat = 48 from rfl]
    omega
  have mid := (Flow.plain st).trans (Flow.push step (Nat.le_trans (sub8Bound avail) le))
  have keep (i : BitVec 5) (i4 : i ≠ 4) (i6 : i ≠ 6) (i7 : i ≠ 7) (i13 : i ≠ 13) :
      reg (stage r (k+4)) i = reg (stage r k) i := by
    rw [step.regs i i4,v.other i i6,u.other i i7,h.other i i13]
  refine ⟨step.dest,step.ptr,⟨step.keep avail,step.top⟩,ioWords s.frame mid,?_,?_,?_,
    (keep 12 (by decide) (by decide) (by decide) (by decide)).trans s.second,
    (keep 14 (by decide) (by decide) (by decide) (by decide)).trans s.proc,
    (keep 15 (by decide) (by decide) (by decide) (by decide)).trans s.flag,
    (keep 3 (by decide) (by decide) (by decide) (by decide)).trans s.ufds,
    (keep 5 (by decide) (by decide) (by decide) (by decide)).trans s.bp,s.flow.trans (ioWiden mid le')⟩
  · rw [step.regs 7 (by decide),v.other 7 (by decide),u.val,h.other 5 (by decide),s.bp]
    exact pipeReadAddr _
  · rw [step.regs 6 (by decide),v.val,u.other 5 (by decide),h.other 5 (by decide),s.bp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r entry) 4 + ·) (by decide)
  · rw [step.regs 13 (by decide),v.other 13 (by decide),u.other 13 (by decide),h.val,s.first]

private theorem freeCount_stack (f : Flow r k l (StackPart sp)) (i : Nat) (hi : i ≤ 128) :
    freeCount (r.state l).cpu.external i = freeCount (r.state k).cpu.external i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [freeCount,freeCount,ih (by omega)]
    have h := ofileAddr_bounds ⟨i,by omega⟩
    change 0x211d60 ≤ (num (0x211d60+24*i)).toNat ∧ (num (0x211d60+24*i)).toNat + 24 ≤ 0x212960 at h
    unfold freeBit
    rw [flowMemLoadEq f _ _ (by omega) (fun j hj hit => by
      have ha := small_add (a := num (0x211d60+24*i)) (i := j) (by omega)
      have := hit.1
      omega)]

private theorem finishCreateError {x y : Fin 32} {u : Nat} (o : Ordinary r)
    (a : Entering r k root 0x202cc0 ret 6) (room : Cell (r.state k).cpu.external (pipeSp r k - 8))
    (c : CreateCall r k u root ret buf who x y)
    (failure : SyscallResult r u l root 0x202d8e (reg (stage r u) 4) 0xffffffffffffffe8 P)
    (allowed : ∀ z, P z → StackPart (reg (stage r u) 4) z) :
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) 0xffffffffffffffe8 (StackPart (reg (stage r k) 4)) := by
  obtain ⟨test,z,_⟩ := test64SelfStep o failure.dest 0x48 0xc0 (by decide) rfl rfl b202d8e
  have nz : cc (stage r (l+1)) 5 = true := by
    rw [cc,condHolds_5,←condHolds_4,←cc,z]
    change (!(decide (reg (stage r l) 0 = 0))) = true
    rw [failure.rax]
    decide
  have br := cond32 o test.dest 5 0xffffff72 true nz b202d91 (by decide)
  have lo := a.stack.words.first.lo
  have le : (reg (stage r u) 4).toNat ≤ (reg (stage r k) 4 - 48).toNat := by
    rw [c.ptr]
    have bound := sub8Bound room
    unfold pipeSp at *
    simp only [BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl,show (24 : Word).toNat = 24 from rfl] at *
    omega
  have le' : (reg (stage r k) 4 - 48).toNat ≤ (reg (stage r k) 4).toNat := by
    rw [BitVec.toNat_sub, show (48 : Word).toNat = 48 from rfl]
    omega
  have tail := ioWiden ((failure.flow.allow allowed).trans (.plain (test.still.trans br.still))) le
  refine ⟨_,sysPipe2_return o br.dest ?_ (ioWords c.frame tail) a.low ?_
    (c.flow.trans (ioWiden tail le'))⟩
  · rw [br.regs,test.regs,failure.rsp,c.ptr,BitVec.sub_add_cancel]
  · rw [br.regs,test.regs,failure.rax]

theorem sysPipe2_emfile (o : Ordinary r) (a : Entering r k root 0x202cc0 ret 6)
    (ok : pipeFlagsOK (reg (stage r k) 2))
    (di : reg (stage r k) 7 = Roles.procAddr who) (si : reg (stage r k) 6 = buf)
    (room : Space (r.state k).cpu.external (pipeSp r k) 2)
    (row : Transfer.Row who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (span : Span live buf.toNat 8) (tables : LiveTables (r.state k).cpu.external)
    (full : ¬ TwoFds (r.state k).cpu.external who ∨ freeCount (r.state k).cpu.external 128 < 2) :
    ∃ l, SyscallResult r k l root ret (reg (stage r k) 4) 0xffffffffffffffe8 (StackPart (reg (stage r k) 4)) := by
  rcases sysPipe2_select o a ok di si room row sparse span tables with ⟨u,x,y,s⟩ | ⟨_,done⟩
  · have few := full.resolve_left (not_not_intro ⟨x,y,s.ordered,s.vacantA,s.vacantB⟩)
    have c := sysPipe2_to_create o s room a.stack.words.first.toCell
    have top := c.top
    rw [←c.ptr] at top
    have failure := pipeCreate_insufficient o c.dest (tables.flow c.flow) top (by decide)
      (by rw [freeCount_stack c.flow _ (by decide)]; exact few)
    exact finishCreateError o a room.fst c failure (fun _ hit => False.elim hit)
  · exact done

private theorem shiftCloexec (o : Ordinary r) (h : Reached r k root 0x202d97) :
    Changed r k root 0x202d9b 15 ((lo (stage r k) 15 >>> 19).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x202d9b
    (shr_r32_imm8_rex_effect_step 0x202d97 0x41 0xef 0x13 (by decide) rfl rfl)
    (shr_r32_imm8_rex_effect_exact 0x202d97 0x41 0xef 0x13 (by decide) rfl rfl)
    h.pc b202d97 rfl rfl
  exact Fetched.change step o e.writes fun j ne => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

private theorem pipeInc (o : Ordinary r) (h : Reached r k root p) (b : Slice p [0xff,0xc0]) :
    Changed r k root (p+2) 0 ((lo (stage r k) 0 + 1).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+2)
    (inc_r32_effect_step p 0xc0 rfl rfl)
    (inc_r32_effect_exact p 0xc0 rfl rfl)
    h.pc b rfl rfl
  exact Fetched.change step o e.writes fun j ne => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl

structure Pipe2Slot (r : KernelRun) (k l : Nat) (root pc : Word) (who : Fin 16)
    (fd : Fin 32) (file : Fin 128) : Prop where
  dest : Reached r l root pc
  flow : Flow r k l (FdSlotBytes who fd)
  value : fdOfile (r.state l).cpu.external who fd = file.val+1
  flags : fdFlags (r.state l).cpu.external who fd = (reg (stage r k) 15).setWidth 8
  regs : ∀ j, j ≠ 0 → reg (stage r l) j = reg (stage r k) j

theorem sysPipe2_installRd {fd : Fin 32} {file : Fin 128}
    (o : Ordinary r) (h : Reached r k root 0x202d9b)
    (proc : reg (stage r k) 14 = Roles.procAddr who) (idx : reg (stage r k) 13 = num fd.val)
    (rd : Backed (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffd0) 4)
    (val : memLoad (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffd0) 32 = BitVec.ofNat 32 file.val)
    (tables : LiveTables (r.state k).cpu.external) :
    Pipe2Slot r k (k+4) root 0x202db1 who fd file := by
  have s0 : Changed r k root 0x202d9e 0 (num (ramReadU32 (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffd0)).toNat) :=
    load32LowStep o h 0 (.base 5 (.d8 0xd0)) (by decide) rfl rfl b202d9b rfl rd
  have s1 := pipeInc o s0.dest b202d9e
  have h2 : Reached r (k+2) root 0x202da0 := s1.dest
  have st := s0.still.trans s1.still
  have live := tables.flow (P := fun _ => False) (.plain st)
  have bounds := fdAddr_bounds who fd
  have fb := fdFlagsAddr_val who fd
  have eq2 : (AddrMode.sib 14 (some 13) 2 (.d32 0x308)).addr (stage r (k+2)) (0x202da0 + num (4+5)) = fdAddr who fd := by
    change reg (stage r (k+2)) 14 + (reg (stage r (k+2)) 13 <<< 2) + (0x308#32).signExtend 64 = fdAddr who fd
    rw [s1.other 14 (by decide),s0.other 14 (by decide),proc,s1.other 13 (by decide),s0.other 13 (by decide),idx]
    exact fd_sib_addr who fd
  obtain ⟨h3,regs3,f3,m3⟩ := store16RexStep (P := FdSlotBytes who fd) o h2
    0x43 (by decide) 0 (.sib 14 (some 13) 2 (.d32 0x308)) (by decide) rfl rfl b202da0 eq2
    (live.writable (by omega) (by omega)) (by omega) (fun j hj => by
      simpa [BitVec.add_zero] using fdSlotStoreMask who fd 0 2 (by decide) j hj)
  have eq3 : (AddrMode.sib 14 (some 13) 2 (.d32 0x30a)).addr (stage r (k+3)) (0x202da9 + num (3+5)) = fdFlagsAddr who fd := by
    change reg (stage r (k+3)) 14 + (reg (stage r (k+3)) 13 <<< 2) + (0x30a#32).signExtend 64 = fdFlagsAddr who fd
    rw [regs3 14,regs3 13,s1.other 14 (by decide),s0.other 14 (by decide),proc,s1.other 13 (by decide),s0.other 13 (by decide),idx]
    exact fdFlags_sib_addr who fd
  have h3' : Reached r (k+3) root 0x202da9 := h3
  obtain ⟨h4,regs4,f4,m4⟩ := store8RexStep (P := FdSlotBytes who fd) o h3'
    0x47 (by decide) 7 (.sib 14 (some 13) 2 (.d32 0x30a)) (by decide) rfl rfl b202da9 eq3
    ((live.flow f3).writable (by omega) (by omega)) (by omega) (fun j hj => by
      rw [fdFlagsAddr_eq]; exact fdSlotStoreMask who fd 2 1 (by decide) j hj)
  refine ⟨h4,(Direct.Flow.plain st).trans (f3.trans f4),?_,?_,?_⟩
  · unfold fdOfile
    rw [memLoad_after_store_disjoint 16 m4 (by omega) (by omega) (.inl (by omega))]
    rw [memLoad_after_store_self m3 (by omega) (by decide) (by decide)]
    change ((reg (stage r (k+2)) 0).setWidth 16).toNat = file.val+1
    rw [s1.val,lo,s0.val,num_word_eq_memLoad32,val]
    simp only [BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_ofNat,show (1 : BitVec 32).toNat = 1 from rfl]
    omega
  · unfold fdFlags
    rw [memLoad_after_store_self m4 (by omega) (by decide) (by decide)]
    change (reg (stage r (k+3)) 15).setWidth 8 = _
    rw [regs3 15,s1.other 15 (by decide),s0.other 15 (by decide)]
  · intro j ne
    rw [regs4 j,regs3 j,s1.other j ne,s0.other j ne]

theorem sysPipe2_installWr {fd : Fin 32} {file : Fin 128}
    (o : Ordinary r) (h : Reached r k root 0x202db1)
    (proc : reg (stage r k) 14 = Roles.procAddr who) (idx : reg (stage r k) 12 = num fd.val)
    (rd : Backed (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffd4) 4)
    (val : memLoad (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffd4) 32 = BitVec.ofNat 32 file.val)
    (tables : LiveTables (r.state k).cpu.external) :
    Pipe2Slot r k (k+4) root 0x202dc7 who fd file := by
  have s0 : Changed r k root 0x202db4 0 (num (ramReadU32 (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffd4)).toNat) :=
    load32LowStep o h 0 (.base 5 (.d8 0xd4)) (by decide) rfl rfl b202db1 rfl rd
  have s1 := pipeInc o s0.dest b202db4
  have h2 : Reached r (k+2) root 0x202db6 := s1.dest
  have st := s0.still.trans s1.still
  have live := tables.flow (P := fun _ => False) (.plain st)
  have bounds := fdAddr_bounds who fd
  have fb := fdFlagsAddr_val who fd
  have eq2 : (AddrMode.sib 14 (some 12) 2 (.d32 0x308)).addr (stage r (k+2)) (0x202db6 + num (4+5)) = fdAddr who fd := by
    change reg (stage r (k+2)) 14 + (reg (stage r (k+2)) 12 <<< 2) + (0x308#32).signExtend 64 = fdAddr who fd
    rw [s1.other 14 (by decide),s0.other 14 (by decide),proc,s1.other 12 (by decide),s0.other 12 (by decide),idx]
    exact fd_sib_addr who fd
  obtain ⟨h3,regs3,f3,m3⟩ := store16RexStep (P := FdSlotBytes who fd) o h2
    0x43 (by decide) 0 (.sib 14 (some 12) 2 (.d32 0x308)) (by decide) rfl rfl b202db6 eq2
    (live.writable (by omega) (by omega)) (by omega) (fun j hj => by
      simpa [BitVec.add_zero] using fdSlotStoreMask who fd 0 2 (by decide) j hj)
  have eq3 : (AddrMode.sib 14 (some 12) 2 (.d32 0x30a)).addr (stage r (k+3)) (0x202dbf + num (3+5)) = fdFlagsAddr who fd := by
    change reg (stage r (k+3)) 14 + (reg (stage r (k+3)) 12 <<< 2) + (0x30a#32).signExtend 64 = fdFlagsAddr who fd
    rw [regs3 14,regs3 12,s1.other 14 (by decide),s0.other 14 (by decide),proc,s1.other 12 (by decide),s0.other 12 (by decide),idx]
    exact fdFlags_sib_addr who fd
  have h3' : Reached r (k+3) root 0x202dbf := h3
  obtain ⟨h4,regs4,f4,m4⟩ := store8RexStep (P := FdSlotBytes who fd) o h3'
    0x47 (by decide) 7 (.sib 14 (some 12) 2 (.d32 0x30a)) (by decide) rfl rfl b202dbf eq3
    ((live.flow f3).writable (by omega) (by omega)) (by omega) (fun j hj => by
      rw [fdFlagsAddr_eq]; exact fdSlotStoreMask who fd 2 1 (by decide) j hj)
  refine ⟨h4,(Direct.Flow.plain st).trans (f3.trans f4),?_,?_,?_⟩
  · unfold fdOfile
    rw [memLoad_after_store_disjoint 16 m4 (by omega) (by omega) (.inl (by omega))]
    rw [memLoad_after_store_self m3 (by omega) (by decide) (by decide)]
    change ((reg (stage r (k+2)) 0).setWidth 16).toNat = file.val+1
    rw [s1.val,lo,s0.val,num_word_eq_memLoad32,val]
    simp only [BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_ofNat,show (1 : BitVec 32).toNat = 1 from rfl]
    omega
  · unfold fdFlags
    rw [memLoad_after_store_self m4 (by omega) (by decide) (by decide)]
    change (reg (stage r (k+3)) 15).setWidth 8 = _
    rw [regs3 15,s1.other 15 (by decide),s0.other 15 (by decide)]
  · intro j ne
    rw [regs4 j,regs3 j,s1.other j ne,s0.other j ne]

def pipeFdFlag (flags : Word) : BitVec 8 :=
  (((flags.setWidth 32 >>> 19).setWidth 64).setWidth 8)

structure Pipe2Installed (r : KernelRun) (k l : Nat) (root : Word) (who : Fin 16)
    (a b : Fin 32) (rd wr : Fin 128) : Prop where
  dest : Reached r l root 0x202dc7
  flow : Flow r k l (fun x => FdSlotBytes who a x ∨ FdSlotBytes who b x)
  av : fdOfile (r.state l).cpu.external who a = rd.val+1
  bv : fdOfile (r.state l).cpu.external who b = wr.val+1
  af : fdFlags (r.state l).cpu.external who a = pipeFdFlag (reg (stage r k) 15)
  bf : fdFlags (r.state l).cpu.external who b = pipeFdFlag (reg (stage r k) 15)
  other : ∀ s j, (who ≠ s ∨ a ≠ j) → (who ≠ s ∨ b ≠ j) →
    fdOfile (r.state l).cpu.external s j = fdOfile (r.state k).cpu.external s j ∧
    fdFlags (r.state l).cpu.external s j = fdFlags (r.state k).cpu.external s j
  regs : ∀ j, j ≠ 0 → j ≠ 15 → reg (stage r l) j = reg (stage r k) j

variable {a b : Fin 32} {rd wr : Fin 128}

structure BootReserved (m : Ram) : Prop where
  files : ∀ i : Fin 128, i.val < 8 → ofileRefs m i ≠ 0
  pipes : ∀ i : Fin 16, i.val < 4 → pipeUsed m i ≠ 0

theorem pipeCreate_avoids_reserved {m : Ram} {slot : Fin 16}
    (reserved : BootReserved m) (rf : ofileRefs m rd = 0) (wf : ofileRefs m wr = 0)
    (pf : pipeUsed m slot = 0) : 8 ≤ rd.val ∧ 8 ≤ wr.val ∧ 4 ≤ slot.val :=
  ⟨Nat.le_of_not_gt (fun lt => reserved.files rd lt rf),
   Nat.le_of_not_gt (fun lt => reserved.files wr lt wf),
   Nat.le_of_not_gt (fun lt => reserved.pipes slot lt pf)⟩

theorem pipe2Install_preserves_confinedFds
    (inst : Pipe2Installed r k l root who a b rd wr)
    (conf : ConfinedFds (r.state k).cpu.external) (rdOk : 8 ≤ rd.val) (wrOk : 8 ≤ wr.val) :
    ConfinedFds (r.state l).cpu.external := by
  intro s j d w found
  have bound := (Pipes.object d w).isLt
  by_cases same : who = s
  · subst s
    by_cases ja : a = j
    · subst j; rw [inst.av] at found; omega
    by_cases jb : b = j
    · subst j; rw [inst.bv] at found; omega
    obtain ⟨v,f⟩ := inst.other who j (.inr ja) (.inr jb)
    rw [v] at found
    rw [f]; exact conf who j d w found
  · obtain ⟨v,f⟩ := inst.other s j (.inl same) (.inl same)
    rw [v] at found
    rw [f]; exact conf s j d w found

theorem sysPipe2_install (o : Ordinary r) (h : Reached r k root 0x202d97)
    (proc : reg (stage r k) 14 = Roles.procAddr who)
    (ax : reg (stage r k) 13 = num a.val) (bx : reg (stage r k) 12 = num b.val) (ne : a ≠ b)
    (rback : Backed (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffd0) 4)
    (wback : Backed (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffd4) 4)
    (rval : memLoad (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffd0) 32 = BitVec.ofNat 32 rd.val)
    (wval : memLoad (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffd4) 32 = BitVec.ofNat 32 wr.val)
    (rhigh : (reg (stage r k) 5 + 0xffffffffffffffd0).toNat + 4 ≤ 0x1600000)
    (low : 0x222ae0 ≤ (reg (stage r k) 5 + 0xffffffffffffffd4).toNat)
    (high : (reg (stage r k) 5 + 0xffffffffffffffd4).toNat + 4 ≤ 0x1600000)
    (tables : LiveTables (r.state k).cpu.external) :
    Pipe2Installed r k (k+9) root who a b rd wr := by
  have s := shiftCloexec o h
  have sf : Flow r k (k+1) (fun _ => False) := .plain s.still
  have x := sysPipe2_installRd (fd := a) (file := rd) (who := who) o s.dest
    ((s.other 14 (by decide)).trans proc) ((s.other 13 (by decide)).trans ax)
    (by
      rw [s.other 5 (by decide)]
      refine ⟨rback.lo,rback.hi,fun i hi => ?_⟩
      have addr := small_add (a := reg (stage r k) 5 + 0xffffffffffffffd0) (i := i) (by omega)
      exact sf.live _ (.inl (by omega)) (rback.live i hi))
    (by
      rw [s.other 5 (by decide)]
      exact (flowMemLoadEq sf _ 32 rhigh (fun _ _ h => h)).trans rval)
    (tables.flow sf)
  have fx : Flow r k (k+5) (FdSlotBytes who a) := (Direct.Flow.plain s.still).trans x.flow
  have y := sysPipe2_installWr (fd := b) (file := wr) (who := who) o x.dest
    ((x.regs 14 (by decide)).trans ((s.other 14 (by decide)).trans proc))
    ((x.regs 12 (by decide)).trans ((s.other 12 (by decide)).trans bx))
    (by
      rw [x.regs 5 (by decide),s.other 5 (by decide)]
      refine ⟨wback.lo,wback.hi,fun i hi => ?_⟩
      have ad := small_add (a := reg (stage r k) 5 + 0xffffffffffffffd4) (i := i) (by omega)
      exact fx.live _ (.inl (by omega)) (wback.live i hi))
    (by
      rw [x.regs 5 (by decide),s.other 5 (by decide)]
      rw [flowMemLoadEq fx _ 32 high]
      · exact wval
      · intro i hi hit
        have ad := small_add (a := reg (stage r k) 5 + 0xffffffffffffffd4) (i := i) (by omega)
        have bounds := fdAddr_bounds who a
        unfold FdSlotBytes RangeMask at hit
        omega)
    (tables.flow fx)
  have first := fdReadPreserved_otherFd (s2 := who) (.inr ne.symm) y.flow
  refine ⟨y.dest,fx.join y.flow,first.1.trans x.value,y.value,?_,?_,?_,?_⟩
  · rw [first.2,x.flags,s.val]; rfl
  · rw [y.flags,x.regs 15 (by decide),s.val]; rfl
  · intro z j n1 n2
    have a1 := fdReadPreserved_otherFd n1 fx
    have a2 := fdReadPreserved_otherFd n2 y.flow
    exact ⟨a2.1.trans a1.1,a2.2.trans a1.2⟩
  · intro j j0 j15
    rw [y.regs j j0,x.regs j j0,s.other j j15]

theorem sysPipe2_exhausted (o : Ordinary r) (a : Entering r k root 0x202cc0 ret 6)
    (ok : pipeFlagsOK (reg (stage r k) 2))
    (di : reg (stage r k) 7 = Roles.procAddr who) (si : reg (stage r k) 6 = buf)
    (room : Space (r.state k).cpu.external (pipeSp r k) 5)
    (row : Transfer.Row who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (span : Span live buf.toNat 8) (tables : LiveTables (r.state k).cpu.external)
    (full : (¬ TwoFds (r.state k).cpu.external who ∨ freeCount (r.state k).cpu.external 128 < 2) ∨
      ∀ slot : Fin 16, pipeUsed (r.state k).cpu.external slot ≠ 0) :
    ∃ l, SyscallResult r k l root ret (reg (stage r k) 4) 0xffffffffffffffe8 (StackPart (reg (stage r k) 4)) := by
  have short : Space (r.state k).cpu.external (pipeSp r k) 2 := ⟨room.fst,room.rest.fst,True.intro⟩
  rcases full with limit|all
  · exact sysPipe2_emfile o a ok di si short row sparse span tables limit
  by_cases few : freeCount (r.state k).cpu.external 128 < 2
  · exact sysPipe2_emfile o a ok di si short row sparse span tables (.inr few)
  rcases sysPipe2_select o a ok di si short row sparse span tables with ⟨u,x,y,s⟩ | ⟨_,done⟩
  · have c := sysPipe2_to_create o s short a.stack.words.first.toCell
    have enter : Entering r (u+4) root 0x2023c0 0x202d8e 4 :=
      ⟨c.dest,Stack.start (by rw [c.ptr]; exact flowSpace c.flow room.rest)
        (by rw [c.ptr]; exact c.top),by decide⟩
    have failure := pipeCreate_exhausted o enter (tables.flow c.flow)
      (by rw [freeCount_stack c.flow _ (by decide)]; exact Nat.le_of_not_gt few)
      (fun i => by rw [pipeUsed_stack c.flow i]; exact all i)
    exact finishCreateError o a room.fst c failure (fun _ hit => hit)
  · exact done

variable {slot : Fin 16} {u t v : Nat}

def Pipe2Tables (slot : Fin 16) (rd wr : Fin 128) (x : Word) : Prop :=
  PipeBytes slot x ∨ OfileBytes rd x ∨ OfileBytes wr x

def Pipe2Writes (sp : Word) (who slot : Fin 16) (a b : Fin 32) (rd wr : Fin 128) (x : Word) : Prop :=
  (StackPart sp x ∨ Pipe2Tables slot rd wr x) ∨ (FdSlotBytes who a x ∨ FdSlotBytes who b x)

private theorem tablesBounds {x : Word} (hit : Pipe2Tables slot rd wr x) :
    0x211d60 ≤ x.toNat ∧ x.toNat < 0x222ae0 := by
  have p := pipeAddr_bounds slot
  have d := ofileAddr_bounds rd
  have w := ofileAddr_bounds wr
  unfold Pipe2Tables PipeBytes OfileBytes RangeMask at hit
  omega

private theorem tablesFds (fl : Flow r k l (fun x => StackPart sp x ∨ Pipe2Tables slot rd wr x))
    (s : Fin 16) (j : Fin 32) :
    fdOfile (r.state l).cpu.external s j = fdOfile (r.state k).cpu.external s j ∧
    fdFlags (r.state l).cpu.external s j = fdFlags (r.state k).cpu.external s j := by
  apply fdReadPreserved_of_flow fl
  intro i hi hit
  have bd := fdAddr_bounds s j
  have addr := small_add (a := fdAddr s j) (i := i) (by omega)
  rcases hit with stack|tables
  · have := stack.1; omega
  · have := tablesBounds tables; omega

private theorem pipe2Words {vs : List Word}
    (w : Words (r.state k).cpu.external sp vs)
    (fl : Flow r k l (Pipe2Writes sp who slot a b rd wr))
    (lo : 0x1200000 ≤ sp.toNat) :
    Words (r.state l).cpu.external sp vs := by
  apply w.above
  intro x ge hi
  apply fl.frame _ (.inl hi)
  rintro ((stack|tables)|fa|fb)
  · have := stack.2; omega
  · have := tablesBounds tables; omega
  · have := fdAddr_bounds who a; unfold FdSlotBytes RangeMask at fa; omega
  · have := fdAddr_bounds who b; unfold FdSlotBytes RangeMask at fb; omega

structure Pipe2Placed (r : KernelRun) (k l : Nat) (root ret buf : Word) (who slot : Fin 16)
    (a b : Fin 32) (rd wr : Fin 128) : Prop where
  first : FirstPipe (r.state k).cpu.external slot
  pair : FilePair (r.state k).cpu.external rd wr
  placed : ∃ m, Flow r k m (fun x => StackPart (reg (stage r k) 4) x ∨ Pipe2Tables slot rd wr x) ∧
    Pipe2Installed r m l root who a b rd wr ∧ reg (stage r m) 15 = reg (stage r k) 2
  frame : Words (r.state l).cpu.external (reg (stage r k) 4 - 48) (readStack r k ret).tail
  proc : reg (stage r l) 14 = Roles.procAddr who
  ufds : reg (stage r l) 3 = buf
  bp : reg (stage r l) 5 = reg (stage r k) 4 - 8
  ptr : reg (stage r l) 4 = pipeSp r k
  left : reg (stage r l) 13 = num a.val
  right : reg (stage r l) 12 = num b.val
  pipe : FreshPipe (r.state l).cpu.external slot
  reader : FreshFile (r.state l).cpu.external rd slot false
  writer : FreshFile (r.state l).cpu.external wr slot true

theorem Pipe2Placed.flow (h : Pipe2Placed r k l root ret buf who slot a b rd wr) :
    Flow r k l (Pipe2Writes (reg (stage r k) 4) who slot a b rd wr) := by
  obtain ⟨_,f,i,_⟩ := h.placed
  exact f.join i.flow

theorem Pipe2Placed.other (h : Pipe2Placed r k l root ret buf who slot a b rd wr)
    (s : Fin 16) (j : Fin 32) (na : who ≠ s ∨ a ≠ j) (nb : who ≠ s ∨ b ≠ j) :
    fdOfile (r.state l).cpu.external s j = fdOfile (r.state k).cpu.external s j ∧
    fdFlags (r.state l).cpu.external s j = fdFlags (r.state k).cpu.external s j := by
  obtain ⟨_,f,i,_⟩ := h.placed
  have old := tablesFds f s j
  have same := i.other s j na nb
  exact ⟨same.1.trans old.1,same.2.trans old.2⟩

theorem Pipe2Placed.confined (h : Pipe2Placed r k l root ret buf who slot a b rd wr)
    (reserved : BootReserved (r.state k).cpu.external) (conf : ConfinedFds (r.state k).cpu.external) :
    8 ≤ rd.val ∧ 8 ≤ wr.val ∧ 4 ≤ slot.val ∧ ConfinedFds (r.state l).cpu.external := by
  obtain ⟨dr,dw,ds⟩ := pipeCreate_avoids_reserved reserved h.pair.first.1 h.pair.second h.first.1
  obtain ⟨m,f,i,_⟩ := h.placed
  refine ⟨dr,dw,ds,pipe2Install_preserves_confinedFds i ?_ dr dw⟩
  intro s j d w hit
  have old := tablesFds f s j
  rw [old.1] at hit
  rw [old.2]
  exact conf s j d w hit

private theorem createMaskInFrame {start : Word} (low : 0x1200000 ≤ start.toNat) (localLow : 0x1200000 ≤ (start-56).toNat)
    (h : sp = start - 48 - 24 - 8) :
    ∀ x, CreateMask sp (start-56) (start-52) slot rd wr x →
      StackPart (start-48) x ∨ Pipe2Tables slot rd wr x := by
  intro x hit
  have a48 : (start-48).toNat = start.toNat-48 := by
    rw [BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl]; omega
  have a56 : (start-56).toNat = start.toNat-56 := by
    rw [BitVec.toNat_sub,show (56 : Word).toNat = 56 from rfl]; omega
  have a52 : (start-52).toNat = start.toNat-52 := by
    rw [BitVec.toNat_sub,show (52 : Word).toNat = 52 from rfl]; omega
  have b : sp.toNat ≤ (start-48).toNat := by
    rw [h]; simp only [BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl,
      show (24 : Word).toNat = 24 from rfl,show (8 : Word).toNat = 8 from rfl]; omega
  rcases hit with stack|pipe|(fr|ra)|(fw|wa)
  · exact .inl ⟨stack.1,Nat.lt_of_lt_of_le stack.2 b⟩
  · exact .inr (.inl pipe)
  · exact .inr (.inr (.inl fr))
  · left; unfold RangeMask at ra; unfold StackPart; omega
  · exact .inr (.inr (.inr fw))
  · left; unfold RangeMask at wa; unfold StackPart; omega

theorem sysPipe2_place (o : Ordinary r) (start : Entering r k root 0x202cc0 ret 6)
    (s : SelectedFds r k u root ret buf who a b)
    (room : Space (r.state k).cpu.external (pipeSp r k) 5)
    (tables : LiveTables (r.state k).cpu.external)
    (rArea : StackOut (r.state k).cpu.external (reg (stage r k) 4 - 56))
    (wArea : StackOut (r.state k).cpu.external (reg (stage r k) 4 - 52))
    (ample : 2 ≤ freeCount (r.state k).cpu.external 128)
    (first : FirstPipe (r.state k).cpu.external slot)
    (pair : FilePair (r.state k).cpu.external rd wr) :
    ∃ l, Pipe2Placed r k l root ret buf who slot a b rd wr := by
  have short : Space (r.state k).cpu.external (pipeSp r k) 2 := ⟨room.fst,room.rest.fst,True.intro⟩
  have c := sysPipe2_to_create o s short start.stack.words.first.toCell
  have enter : Entering r (u+4) root 0x2023c0 0x202d8e 4 :=
    ⟨c.dest,Stack.start (by rw [c.ptr]; exact flowSpace c.flow room.rest)
      (by rw [c.ptr]; exact c.top),by decide⟩
  have low := start.stack.words.first.lo
  have first' : FirstPipe (r.state (u+4)).cpu.external slot :=
    ⟨(pipeUsed_stack c.flow slot).trans first.1,fun j lt => by
      rw [pipeUsed_stack c.flow]; exact first.2 j lt⟩
  have pair' := pair.move c.flow (fun i x hit bad => by
    have bd := ofileAddr_bounds i
    have := bad.1
    unfold OfileBytes RangeMask at hit; omega)
  have above : (reg (stage r (u+4)) 4).toNat + 8 ≤ (reg (stage r k) 4 - 56).toNat := by
    rw [c.ptr,pipeSp]
    simp only [BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl,
      show (24 : Word).toNat = 24 from rfl,show (8 : Word).toNat = 8 from rfl,show (56 : Word).toNat = 56 from rfl]
    omega
  have apart : (reg (stage r k) 4 - 56).toNat + 4 ≤ (reg (stage r k) 4 - 52).toNat := by
    simp only [BitVec.toNat_sub,show (52 : Word).toNat = 52 from rfl,show (56 : Word).toNat = 56 from rfl]
    omega
  obtain ⟨t,h⟩ := pipeCreate_success o enter (tables.flow c.flow)
    (by rw [freeCount_stack c.flow _ (by decide)]; exact ample)
    first' pair' c.rd c.wr (rArea.move c.flow) (wArea.move c.flow) above apart
  obtain ⟨test,z,_⟩ := test64SelfStep o h.returned.dest 0x48 0xc0 (by decide) rfl rfl b202d8e
  have nz : cc (stage r (t+1)) 5 = false := by
    rw [cc,condHolds_5,←condHolds_4,←cc,z]
    change (!(decide (reg (stage r t) 0 = 0))) = false
    rw [h.returned.rax]; decide
  have br := cond32 o test.dest 5 0xffffff72 false nz b202d91 (by decide)
  have st := test.still.trans br.still
  have front := (h.returned.flow.trans (.plain st)).allow (createMaskInFrame low rArea.low c.ptr)
  have wide : (reg (stage r k) 4 - 48).toNat ≤ (reg (stage r k) 4).toNat := by
    rw [BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl]; omega
  have pre : Flow r k (t+2) (fun x => StackPart (reg (stage r k) 4) x ∨ Pipe2Tables slot rd wr x) :=
    (c.flow.allow fun _ => Or.inl).trans (front.allow fun _ hit => hit.elim
      (fun p => .inl ⟨p.1,Nat.lt_of_lt_of_le p.2 wide⟩) Or.inr)
  have kept (j : BitVec 5) (hj : callee j) (ne : j ≠ 4) : reg (stage r (t+2)) j = reg (stage r (u+4)) j :=
    (br.regs j).trans ((test.regs j).trans (h.returned.callee j hj ne))
  have bp := (kept 5 (by decide) (by decide)).trans c.bp
  have eqR : reg (stage r (t+2)) 5 + 0xffffffffffffffd0 = reg (stage r k) 4 - 56 := by
    rw [bp]; exact pipeReadAddr _
  have eqW : reg (stage r (t+2)) 5 + 0xffffffffffffffd4 = reg (stage r k) 4 - 52 := by
    rw [bp]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  have a13 := (kept 13 (by decide) (by decide)).trans c.first
  have b12 := (kept 12 (by decide) (by decide)).trans c.second
  have proc := (kept 14 (by decide) (by decide)).trans c.proc
  have ne : a ≠ b := by have := s.ordered; intro e; subst b; omega
  have inst := sysPipe2_install (rd := rd) (wr := wr) o br.dest proc a13 b12 ne
    (by rw [eqR]; exact (rArea.move pre).writable.toBacked)
    (by rw [eqW]; exact (wArea.move pre).writable.toBacked)
    (by rw [eqR,stillMemLoadEq st _ _ rArea.high]; exact h.first)
    (by rw [eqW,stillMemLoadEq st _ _ wArea.high]; exact h.second)
    (by rw [eqR]; exact rArea.high) (by rw [eqW]; have := wArea.low; omega)
    (by rw [eqW]; exact wArea.high) (tables.flow pre)
  have tail := (Direct.Flow.plain st).trans inst.flow
  have bd := fdAddr_bounds who a
  have bd' := fdAddr_bounds who b
  have below (x : Word) (hit : FdSlotBytes who a x ∨ FdSlotBytes who b x) : x.toNat < 0x211d60 := by
    unfold FdSlotBytes RangeMask at hit; omega
  refine ⟨_,first,pair,⟨_,pre,inst,(kept 15 (by decide) (by decide)).trans c.flag⟩,
    pipe2Words c.frame (front.join inst.flow) c.frame.first.lo,
    (inst.regs 14 (by decide) (by decide)).trans proc,
    (inst.regs 3 (by decide) (by decide)).trans ((kept 3 (by decide) (by decide)).trans c.ufds),
    (inst.regs 5 (by decide) (by decide)).trans bp,?_,
    (inst.regs 13 (by decide) (by decide)).trans a13,(inst.regs 12 (by decide) (by decide)).trans b12,
    freshPipe_move h.pipe tail ?_,h.reader.move tail ?_,h.writer.move tail ?_⟩
  · rw [inst.regs 4 (by decide) (by decide),br.regs,test.regs,h.returned.rsp,c.ptr,BitVec.sub_add_cancel]
  · intro x hit bad; have := below x bad; have bdP := pipeAddr_bounds slot; unfold PipeBytes RangeMask at hit; omega
  · intro x hit bad; have := below x bad; have bdR := ofileAddr_bounds rd; unfold OfileBytes RangeMask at hit; omega
  · intro x hit bad; have := below x bad; have bdW := ofileAddr_bounds wr; unfold OfileBytes RangeMask at hit; omega

def pipeArray (r : KernelRun) (k : Nat) := reg (stage r k) 4 - 64

private theorem pipePos (start : Cell (r.state k).cpu.external (reg (stage r k) 4)) :
    (pipeSp r k).toNat + 8 = (pipeArray r k).toNat ∧
    (pipeArray r k).toNat + 16 = (reg (stage r k) 4 - 48).toNat ∧
    (reg (stage r k) 4 - 48).toNat ≤ (reg (stage r k) 4).toNat := by
  have lo := start.lo
  unfold pipeSp pipeArray
  simp only [BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl,
    show (24 : Word).toNat = 24 from rfl,show (64 : Word).toNat = 64 from rfl]
  omega

structure Pipe2Out (r : KernelRun) (k l : Nat) (root sp arr buf : Word) (who : Fin 16)
    (a b : Fin 32) : Prop where
  call : AtCall r l root 0x205b90 0x202de3 (sp-8) (Roles.procAddr who) buf arr 8
  flow : Flow r k l (StackPart (arr+16))
  left : memLoad (r.state l).cpu.external arr 32 = BitVec.ofNat 32 a.val
  right : memLoad (r.state l).cpu.external (arr+4) 32 = BitVec.ofNat 32 b.val

theorem sysPipe2_copy_args {arr : Word} (o : Ordinary r)
    (h : Reached r k root 0x202dc7) (left : reg (stage r k) 13 = num a.val)
    (right : reg (stage r k) 12 = num b.val) (di : reg (stage r k) 14 = Roles.procAddr who)
    (si : reg (stage r k) 3 = buf) (bp : reg (stage r k) 5 + 0xffffffffffffffc8 = arr)
    (ptr : reg (stage r k) 4 = sp) (cell : Cell (r.state k).cpu.external (sp-8))
    (area : StackCopy.LocalBuffer (r.state k).cpu.external arr 16)
    (above : sp.toNat ≤ arr.toNat) : Pipe2Out r k (k+7) root sp arr buf who a b := by
  have lo := area.lo
  have hi := area.hi
  have h4 : (arr+4).toNat = arr.toNat+4 := area.addr (i := 4) (by decide)
  have h16 : (arr+16).toNat = arr.toNat+16 := by
    rw [BitVec.toNat_add,show (16 : Word).toNat = 16 from rfl,Nat.mod_eq_of_lt (by omega)]
  have sa := (area.part 0 4 (by decide) (a := arr) (BitVec.add_zero _)).word
  have sb := (area.part 4 4 (by decide) (a := arr+4) rfl).word
  have eq0 : (AddrMode.base 5 (.d8 0xc8)).addr (stage r k) 0x202dcb = arr := bp
  obtain ⟨loc1,g1,_,f1,m1⟩ := ioStore32Rex (P := StackPart (arr+16)) o h 0x44 (by decide) 5
    (.base 5 (.d8 0xc8)) (by decide) rfl rfl b202dc7 eq0 sa.writable sa.high (fun j hj => by
      have addr := small_add (a := arr) (i := j) (by omega)
      unfold StackPart; omega)
  have eq1 : (AddrMode.base 5 (.d8 0xcc)).addr (stage r (k+1)) 0x202dcf = arr+4 := by
    change reg (stage r (k+1)) 5 + 0xffffffffffffffcc = _
    rw [g1 5,←bp,BitVec.add_assoc]; rfl
  have loc1' : Reached r (k+1) root 0x202dcb := loc1
  obtain ⟨loc2,g2,_,f2,m2⟩ := ioStore32Rex (P := StackPart (arr+16)) o loc1' 0x44 (by decide) 4
    (.base 5 (.d8 0xcc)) (by decide) rfl rfl b202dcb eq1 (sb.move f1).writable sb.high (fun j hj => by
      have addr := small_add (a := arr+4) (i := j) (by omega)
      unfold StackPart; omega)
  have loc2' : Reached r (k+2) root 0x202dcf := loc2
  have s2 : Changed r (k+2) root 0x202dd3 2 (reg (stage r (k+2)) 5 + 0xffffffffffffffc8) :=
    lea64Step o loc2' 0x48 (by decide) 2 (.base 5 (.d8 0xc8)) (by decide) rfl rfl b202dcf
  have s3 : Changed r (k+3) root 0x202dd8 1 8 :=
    mov32Imm32Step o s2.dest 0xb9 (by unfold MovImmOpcode; decide) 8 b202dd3
  have s4 : Changed r (k+4) root 0x202ddb 7 (reg (stage r (k+4)) 14) :=
    mov64RRStep o s3.dest 0x4c 0xf7 (by decide) rfl b202dd8
  have s5 : Changed r (k+5) root 0x202dde 6 (reg (stage r (k+5)) 3) :=
    mov64RRStep o s4.dest 0x48 0xde (by decide) rfl b202ddb
  have st := ((s2.still.trans s3.still).trans s4.still).trans s5.still
  have sp6 : reg (stage r (k+6)) 4 = sp := by
    rw [s5.other 4 (by decide),s4.other 4 (by decide),s3.other 4 (by decide),s2.other 4 (by decide),g2 4,g1 4,ptr]
  have c : Pushed r (k+6) root 0x205b90 (sp-8) 0x202de3 :=
    call o s5.dest (by rw [sp6]) (((f1.trans f2).trans (.plain st)).cell cell) 0x2dad b202dde (by decide)
  have tail : Flow r (k+2) (k+7) (StackPart sp) := (Flow.plain st).trans (Flow.push c (sub8Bound cell))
  refine ⟨⟨c.dest,c.ptr,c.keep c.entry,c.top,?_,?_,?_,?_⟩,(f1.trans f2).trans (ioWiden tail (by omega)),?_,?_⟩
  · rw [c.regs 7 (by decide),s5.other 7 (by decide),s4.val,s3.other 14 (by decide),s2.other 14 (by decide),g2 14,g1 14,di]
  · rw [c.regs 6 (by decide),s5.val,s4.other 3 (by decide),s3.other 3 (by decide),s2.other 3 (by decide),g2 3,g1 3,si]
  · rw [c.regs 2 (by decide),s5.other 2 (by decide),s4.other 2 (by decide),s3.other 2 (by decide),s2.val,g2 5,g1 5,bp]
  · rw [c.regs 1 (by decide),s5.other 1 (by decide),s4.other 1 (by decide),s3.val]
  · rw [flowMemLoadEq tail _ _ sa.high (fun j hj hit => by
          have := small_add (a := arr) (i := j) (by omega)
          have := hit.2; omega),
        memLoad_after_store_disjoint 32 m2 sa.high sb.high (.inl (by omega)),
        memLoad_after_store_self m1 sa.high (by decide) (by decide)]
    change (reg (stage r k) 13).setWidth 32 = _
    rw [left]; apply BitVec.eq_of_toNat_eq
    rw [num,BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat]; omega
  · rw [flowMemLoadEq tail _ _ sb.high (fun j hj hit => by
          have := small_add (a := arr+4) (i := j) (by omega)
          have := hit.2; omega),
        memLoad_after_store_self m2 sb.high (by decide) (by decide)]
    change (reg (stage r (k+1)) 12).setWidth 32 = _
    rw [g1 12,right]; apply BitVec.eq_of_toNat_eq
    rw [num,BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat]; omega

def Pipe2CopyMask (sp : Word) (who : Fin 16) (buf x : Word) : Prop :=
  StackPart sp x ∨ StackCopy.Seen (Transfer.userByte who buf) 8 x

structure Pipe2Success (r : KernelRun) (k l : Nat) (root ret buf : Word) (who slot : Fin 16)
    (a b : Fin 32) (rd wr : Fin 128) : Prop where
  returned : SyscallResult r k l root ret (reg (stage r k) 4) 0
    (fun x => Pipe2Writes (reg (stage r k) 4) who slot a b rd wr x ∨
      Pipe2CopyMask (reg (stage r k) 4 - 48) who buf x)
  selected : ∃ i, SelectedFds r k i root ret buf who a b
  done : ∃ i, Pipe2Placed r k i root ret buf who slot a b rd wr ∧
    Flow r i l (Pipe2CopyMask (reg (stage r k) 4 - 48) who buf)
  low : ∀ x, x.toNat < 0x1200000 → ¬ Pipe2CopyMask (reg (stage r k) 4 - 48) who buf x
  first : memLoad (r.state l).cpu.external (Transfer.userAt (homeOf who) buf) 32 = BitVec.ofNat 32 a.val
  second : memLoad (r.state l).cpu.external (Transfer.userAt (homeOf who) buf + 4) 32 = BitVec.ofNat 32 b.val

private theorem pipe2Tail (o : Ordinary r) (h : Reached r k root 0x202de3)
    (s : reg (stage r k) 4 = pipeSp r entry)
    (saved : Words (r.state k).cpu.external (reg (stage r entry) 4 - 48) (readStack r entry ret).tail)
    (low : ret.toNat < 2^32) (ax : reg (stage r k) 0 = 0) :
    Unwound r entry k (k+9) root ret 0 := by
  have j := jump32 o h 0xffffff21 b202de3 (by decide)
  have a : Changed r (k+1) root 0x202d0d 4 (reg (stage r (k+1)) 4 + 24) :=
    add64Imm8Step o j.dest 0x48 0xc4 24 (by decide) rfl rfl b202d09
  have pos : reg (stage r (k+2)) 4 = reg (stage r entry) 4 - 48 := by
    rw [a.val,j.regs,s,pipeSp,BitVec.sub_add_cancel]
  have st := j.still.trans a.still
  have done := ioRestore o a.dest pos (saved.above (.plain st.frame)) low b202d0d b202d0e b202d10
    b202d12 b202d14 b202d16 b202d17
  rw [a.other 0 (by decide),j.regs,ax] at done
  exact ⟨st.trans done.steps,done.dest,done.ptr,done.answer,done.saved⟩

private theorem pipe2OutputWord (st : Still r k l) (span : Span live buf.toNat 8)
    (who : Fin 16) (i : Nat) (le : i + 4 ≤ 8) :
    memLoad (r.state l).cpu.external (Transfer.userAt (homeOf who) buf + num i) 32 =
      memLoad (r.state k).cpu.external (Transfer.userAt (homeOf who) buf + num i) 32 := by
  apply memLoad_eq_of_bytes
  intro j hj
  apply st.high.ram _ (.inr ?_)
  rw [BitVec.add_assoc,num,←BitVec.ofNat_add]
  exact (Transfer.userByte_bounds who span (i := i+j) (by omega)).1

private theorem pipe2LocalBound {x : Word} (top : (reg (stage r k) 4).toNat ≤ 0x1600000)
    (hit : Pipe2Writes (reg (stage r k) 4) who slot a b rd wr x) :
    0x20d210 ≤ x.toNat ∧ x.toNat < 0x1600000 := by
  rcases hit with (st|table)|fa|fb
  · unfold StackPart at st; omega
  · have := tablesBounds table; omega
  · have := fdAddr_bounds who a; unfold FdSlotBytes RangeMask at fa; omega
  · have := fdAddr_bounds who b; unfold FdSlotBytes RangeMask at fb; omega

theorem sysPipe2_copyout (o : Ordinary r) (start : Entering r k root 0x202cc0 ret 6)
    (sel : SelectedFds r k u root ret buf who a b)
    (h : Pipe2Placed r k v root ret buf who slot a b rd wr)
    (ctx : Transfer.CopyContext r k root who live buf 8)
    (area : StackCopy.LocalBuffer (r.state k).cpu.external (pipeArray r k) 16)
    (room : Space (r.state k).cpu.external (pipeSp r k) 12) :
    ∃ l, Pipe2Success r k l root ret buf who slot a b rd wr := by
  obtain ⟨_,_,inst,_⟩ := h.placed
  have top := start.stack.words.first.hi
  obtain ⟨pos,bound,le⟩ := pipePos start.stack.words.first.toCell
  have bp : reg (stage r v) 5 + 0xffffffffffffffc8 = pipeArray r k := by
    rw [h.bp,pipeArray]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  have out := sysPipe2_copy_args o inst.dest h.left h.right h.proc h.ufds bp h.ptr
    (h.flow.cell room.fst) (area.move h.flow) (by omega)
  have arrEnd : pipeArray r k + 16 = reg (stage r k) 4 - 48 := by
    unfold pipeArray
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  have ofl := out.flow
  rw [arrEnd] at ofl
  have ctx' := StackCopy.preserveContext ctx h.flow (fun _ hit => pipe2LocalBound (by omega) hit)
  have ctx'' := StackCopy.preserveContext ctx' ofl (fun _ hit => by unfold StackPart at hit; omega)
  have all := h.flow.join ofl
  have area8 := (area.part 0 8 (by decide) (a := pipeArray r k) (BitVec.add_zero _)).move all
  have below := sub8Bound room.fst
  obtain ⟨back,mv⟩ := StackCopy.copyToUser o out.call (by decide) (flowSpace all room.rest) ctx''
    (by decide) (by decide) area8 (by omega)
  let m := v+7+Transfer.copyCost buf 8
  have tail : Flow r v m (Pipe2CopyMask (reg (stage r k) 4 - 48) who buf) :=
    (ofl.allow (fun _ hit => Or.inl hit)).trans (mv.flow.allow
      (fun x hit => hit.imp_left (fun st => ⟨st.1,by have := st.2; omega⟩)))
  have high (x : Word) (hit : StackCopy.Seen (Transfer.userByte who buf) 8 x) : 2^32 ≤ x.toNat := by
    obtain ⟨i,lt,eq⟩ := hit
    rw [eq]; exact (Transfer.userByte_bounds who ctx.span lt).1
  have saved := h.frame.above (mem' := (r.state m).cpu.external) (fun x ge hi =>
    tail.frame _ (.inl hi) (fun hit => hit.elim (fun st => Nat.not_lt_of_ge ge st.2)
      (fun seen => by have := high x seen; omega)))
  have endAt := pipe2Tail o back.dest (by rw [back.ptr,out.call.ptr,BitVec.sub_add_cancel]) saved start.low back.answer
  have first := (pipe2OutputWord endAt.steps ctx.span who 0 (by decide)).trans
    ((StackCopy.copyWord (bits := 32) mv 0 (by decide) (base := pipeArray r k) (BitVec.add_zero _)).trans out.left)
  have second := (pipe2OutputWord endAt.steps ctx.span who 4 (by decide)).trans
    ((StackCopy.copyWord (bits := 32) mv 4 (by decide) (base := pipeArray r k+4) rfl).trans out.right)
  change memLoad _ (Transfer.userAt _ _ + 0#64) 32 = _ at first
  rw [BitVec.add_zero] at first
  refine ⟨_,ioRebase endAt (h.flow.join tail),⟨u,sel⟩,⟨v,h,tail.trans (.plain endAt.steps)⟩,?_,first,second⟩
  intro x hx hit
  rcases hit with st|seen
  · have := st.1; omega
  · have := high _ seen; omega

theorem sysPipe2_success (o : Ordinary r) (start : Entering r k root 0x202cc0 ret 6)
    (ok : pipeFlagsOK (reg (stage r k) 2)) (proc : reg (stage r k) 7 = Roles.procAddr who)
    (ptr : reg (stage r k) 6 = buf) (ctx : Transfer.CopyContext r k root who live buf 8)
    (area : StackCopy.LocalBuffer (r.state k).cpu.external (pipeArray r k) 16)
    (room : Space (r.state k).cpu.external (pipeSp r k) 12)
    (tables : LiveTables (r.state k).cpu.external) (fds : TwoFds (r.state k).cpu.external who)
    (ample : 2 ≤ freeCount (r.state k).cpu.external 128)
    (available : ∃ i : Fin 16, pipeUsed (r.state k).cpu.external i = 0) :
    ∃ l slot a b rd wr, Pipe2Success r k l root ret buf who slot a b rd wr := by
  have short : Space (r.state k).cpu.external (pipeSp r k) 2 :=
    ⟨room.fst,room.rest.fst,True.intro⟩
  have mid : Space (r.state k).cpu.external (pipeSp r k) 5 :=
    ⟨room.fst,room.rest.fst,room.rest.rest.fst,room.rest.rest.rest.fst,room.rest.rest.rest.rest.fst,True.intro⟩
  obtain ⟨slot,first⟩ := pipeCreate_has_pipe available
  obtain ⟨rd,wr,pair⟩ := pipeCreate_has_files ample
  rcases sysPipe2_select o start ok proc ptr short ctx.words.toRow ctx.sparse ctx.span tables
    with ⟨u,a,b,sel⟩|⟨few,_⟩
  · have rdAddr : pipeArray r k + num 8 = reg (stage r k) 4 - 56 := by
      unfold pipeArray
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (reg (stage r k) 4 + ·) (by decide)
    have wrAddr : pipeArray r k + num 12 = reg (stage r k) 4 - 52 := by
      unfold pipeArray
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      exact congrArg (reg (stage r k) 4 + ·) (by decide)
    obtain ⟨v,placed⟩ := sysPipe2_place o start sel mid tables (area.part 8 4 (by decide) rdAddr).word
      (area.part 12 4 (by decide) wrAddr).word ample first pair
    obtain ⟨l,result⟩ := sysPipe2_copyout o start sel placed ctx area room
    exact ⟨l,slot,a,b,rd,wr,result⟩
  · exact False.elim (few fds)

theorem Pipe2Success.fds (h : Pipe2Success r k l root ret buf who slot a b rd wr) :
    fdOfile (r.state l).cpu.external who a = rd.val+1 ∧
    fdOfile (r.state l).cpu.external who b = wr.val+1 ∧
    fdFlags (r.state l).cpu.external who a = pipeFdFlag (reg (stage r k) 2) ∧
    fdFlags (r.state l).cpu.external who b = pipeFdFlag (reg (stage r k) 2) ∧
    ∀ s j, (who ≠ s ∨ a ≠ j) → (who ≠ s ∨ b ≠ j) →
      fdOfile (r.state l).cpu.external s j = fdOfile (r.state k).cpu.external s j ∧
      fdFlags (r.state l).cpu.external s j = fdFlags (r.state k).cpu.external s j := by
  obtain ⟨v,placed,fl⟩ := h.done
  obtain ⟨_,_,inst,flags⟩ := placed.placed
  have same (s : Fin 16) (j : Fin 32) := fdReadPreserved_of_flow (s := s) (j := j) fl
    (fun i hi => h.low _ (by have bd := fdAddr_bounds s j; rw [small_add (by omega)]; omega))
  refine ⟨(same who a).1.trans inst.av,(same who b).1.trans inst.bv,?_,?_,?_⟩
  · rw [(same who a).2,inst.af,flags]
  · rw [(same who b).2,inst.bf,flags]
  · intro s j na nb
    have old := placed.other s j na nb
    exact ⟨(same s j).1.trans old.1,(same s j).2.trans old.2⟩

def ExistingFds (m m' : Ram) : Prop :=
  ∀ s j, fdOfile m s j ≠ 0 → fdOfile m' s j = fdOfile m s j ∧ fdFlags m' s j = fdFlags m s j

theorem Pipe2Success.existing (h : Pipe2Success r k l root ret buf who slot a b rd wr) :
    ExistingFds (r.state k).cpu.external (r.state l).cpu.external := by
  obtain ⟨_,s⟩ := h.selected
  intro owner j active
  apply h.fds.2.2.2.2
  · by_cases eq : who = owner
    · subst owner; exact .inr (fun e => active (e ▸ s.vacantA))
    · exact .inl eq
  · by_cases eq : who = owner
    · subst owner; exact .inr (fun e => active (e ▸ s.vacantB))
    · exact .inl eq

theorem Pipe2Success.confined (h : Pipe2Success r k l root ret buf who slot a b rd wr)
    (reserved : BootReserved (r.state k).cpu.external) (conf : ConfinedFds (r.state k).cpu.external) :
    8 ≤ rd.val ∧ 8 ≤ wr.val ∧ 4 ≤ slot.val ∧ ConfinedFds (r.state l).cpu.external := by
  obtain ⟨_,placed,fl⟩ := h.done
  obtain ⟨rOk,wOk,pOk,cf⟩ := placed.confined reserved conf
  refine ⟨rOk,wOk,pOk,?_⟩
  intro s j d w hit
  have same := fdReadPreserved_of_flow (s := s) (j := j) fl
    (fun i hi => h.low _ (by have bd := fdAddr_bounds s j; rw [small_add (by omega)]; omega))
  rw [same.1] at hit; rw [same.2]; exact cf s j d w hit

end JobChannel.HTTPS.Agent.Low
