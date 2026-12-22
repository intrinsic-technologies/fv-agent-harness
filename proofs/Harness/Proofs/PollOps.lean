import X86Proofs.Instructions.Cmp.Generated.MImm32.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Or.Generated.Imm8.Triple
import X86Proofs.Instructions.And.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Sbb.Generated.Imm8.Triple
import X86Proofs.Instructions.Shl.Generated.R.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import Harness.Proofs.IoBytes
import Harness.Proofs.IoLoad
import Harness.Proofs.FdConfinement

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

private theorem pcAt (h : Reached r k root p) : (stage r k).RIP = p := by
  letI := binding r k
  exact h.pc

structure PollDenied (r : KernelRun) (k l : Nat) (root : Word) : Prop where
  dest : Reached r l root 0x208760
  nval : reg (stage r l) 1 = 0x20
  keep : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 3 → reg (stage r l) j = reg (stage r k) j
  still : Still r k l
  noCalls : ∀ i, k ≤ i → i < l →
    0x20877c ≤ (stage r i).RIP.toNat ∧ (stage r i).RIP.toNat < 0x2087b4

private theorem pollGuard (o : Ordinary r) (h : Reached r k root 0x20879d)
    (deny : reg (stage r k) 14 ≠ 0x20d210 ∨
      memLoad (r.state k).cpu.external 0x20d4d0 32 = 0)
    (live : LiveTables (r.state k).cpu.external) :
    ∃ l, (l = k+3 ∨ l = k+5) ∧ PollDenied r k l root := by
  have a : Changed r k root 0x2087a2 1 32 := mov32Imm32Step o h 0xb9 (by unfold MovImmOpcode; decide) 32 b20879d
  obtain ⟨b,f⟩ := cmp64Imm32Step o a.dest 0x49 0xfe 0x20d210 (by decide) rfl rfl b2087a2
  have neq : cc (stage r (k+2)) 5 = !(reg (stage r k) 14 == 0x20d210) := by
    rw [cc,f,condHolds_5,cmpSpec_ZF]
    change (!(reg (stage r (k+1)) 14 == 0x20d210)) = _
    rw [a.other 14 (by decide)]
  by_cases hp : reg (stage r k) 14 = 0x20d210
  · rw [hp,beq_self_eq_true] at neq
    have c := cond8 o b.dest 5 0xb5 false neq b2087a9 (by decide)
    have st : Still r k (k+3) := (a.still.trans b.still).trans c.still
    have rd := live.flow (P := fun _ => False) (.plain st)
    obtain ⟨d,fd⟩ := cmpMem32LowStep o (a := 0x20d4d0) c.dest (.rip 0x4d1e)
      (by decide) rfl rfl 0 b2087ab rfl (rd.backed (by decide) (by decide))
    have z : cc (stage r (k+4)) 4 = true := by
      rw [cc,fd,condHolds_4,cmpSpec_ZF,stillMemLoadEq st _ _ (by decide),deny.resolve_left (not_not_intro hp)]
      rfl
    have g := cond8 o d.dest 4 0xac true z b2087b2 (by decide)
    refine ⟨_,Or.inr rfl,g.dest,?_,?_,(st.trans d.still).trans g.still,?_⟩
    · rw [g.regs,d.regs,c.regs,b.regs,a.val]
    · intro j _ ne _
      rw [g.regs,d.regs,c.regs,b.regs,a.other j ne]
    · intro i ge lt
      have : i = k ∨ i = k+1 ∨ i = k+2 ∨ i = k+3 ∨ i = k+4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl
      all_goals first | rw [pcAt h] | rw [pcAt a.dest] | rw [pcAt b.dest] | rw [pcAt c.dest] | rw [pcAt d.dest]
      all_goals decide
  · rw [beq_eq_false_iff_ne.mpr hp] at neq
    have c := cond8 o b.dest 5 0xb5 true neq b2087a9 (by decide)
    refine ⟨_,Or.inl rfl,c.dest,?_,?_,(a.still.trans b.still).trans c.still,?_⟩
    · rw [c.regs,b.regs,a.val]
    · intro j _ ne _
      rw [c.regs,b.regs,a.other j ne]
    · intro i ge lt
      have : i = k ∨ i = k+1 ∨ i = k+2 := by omega
      rcases this with rfl|rfl|rfl
      all_goals first | rw [pcAt h] | rw [pcAt a.dest] | rw [pcAt b.dest]
      all_goals decide

private theorem pollSign (o : Ordinary r) (h : Reached r k root 0x208789) :
    Retained r k root 0x20878b ∧ cc (stage r (k+1)) 8 = (lo (stage r k) 0).msb := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20878b
    (test_r32_r32_effect_step 0x208789 0xc0 rfl)
    (test_r32_r32_effect_exact 0x208789 0xc0 rfl) h.pc b208789 rfl rfl
  have hf := e.flags
  change (testFlags (lo (stage r k) 0 &&& lo (stage r k) 0)).Allows (flags t) at hf
  rw [BitVec.and_self] at hf
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [cc,(Fetched.result step o).next o]
  exact testFlags_sf hf

private theorem pollNetCmp (o : Ordinary r) (h : Reached r k root 0x208796) :
    Retained r k root 0x20879b ∧
    flags (stage r (k+1)) = cmpSpec (lo (stage r k) 0) 0x400 := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20879b
    (cmp_eax_imm32_effect_step 0x208796 0x400)
    (cmp_eax_imm32_effect_exact 0x208796 0x400) h.pc b208796 rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact exactFlags e.flags

def pollRecord (s : Cpu) : Word := reg s 5 + (reg s 12 <<< 3) + 0xfffffffffffffeb0

theorem pollOne_net_deny (o : Ordinary r) (h : Reached r k root 0x20877c)
    (slot : Cell (r.state k).cpu.external (pollRecord (stage r k)))
    (fd : memLoad (r.state k).cpu.external (pollRecord (stage r k)) 32 = 0x400)
    (deny : reg (stage r k) 14 ≠ 0x20d210 ∨
      memLoad (r.state k).cpu.external (reg (stage r k) 14 + 0x2c0) 32 = 0)
    (live : LiveTables (r.state k).cpu.external) :
    ∃ l, (l = k+10 ∨ l = k+12) ∧ PollDenied r k l root ∧
      ∀ i, k ≤ i → i < l → NoIssue r i := by
  let a := pollRecord (stage r k)
  have loA : 0x1200000 ≤ a.toNat := slot.lo
  have hiA : a.toNat + 8 ≤ 0x1600000 := slot.hi
  have rd : Backed (r.state k).cpu.external a 4 :=
    ⟨by omega,Nat.le_trans (by omega : a.toNat+4 ≤ 0x1600000) (by decide),
      fun j hj => slot.live j (by omega)⟩
  have s0 := ioLoad32 o h 0x42 (by decide) 0 (.sib 5 (some 12) 3 (.d32 0xfffffeb0))
    (by decide) rfl rfl b20877c rfl rd
  have ax : reg (stage r (k+1)) 0 = 0x400 := by
    change memLoad (r.state k).cpu.external a 32 = 0x400 at fd
    exact s0.val.trans (congrArg (fun w : BitVec 32 => w.setWidth 64) fd)
  have s1 := mov32Imm32Step o s0.dest 0xb9 (by unfold MovImmOpcode; decide) 0 b208784
  obtain ⟨s2,hsg⟩ := pollSign o s1.dest
  rw [lo,s1.other 0 (by decide),ax] at hsg
  have s3 := cond8 o s2.dest 8 0xd3 false hsg b20878b (by decide)
  have st : Still r k (k+4) := ((s0.still.trans s1.still).trans s2.still).trans s3.still
  have h4 : (a+4).toNat = a.toNat+4 := small_add (a := a) (i := 4) (by omega)
  have rd4 : Backed (r.state (k+4)).cpu.external (a+4) 2 := by
    refine ⟨by omega,Nat.le_trans (by omega : (a+4).toNat+2 ≤ 0x1600000) (by decide),?_⟩
    intro j hj
    have e : a+4+BitVec.ofNat 64 j = a+BitVec.ofNat 64 (4+j) := by
      rw [BitVec.add_assoc,BitVec.ofNat_add]
      rfl
    rw [e,st.frame _ (by rw [small_add (by omega)]; omega)]
    exact slot.live _ (by omega)
  have addr : (AddrMode.sib 5 (some 12) 3 (.d32 0xfffffeb4)).addr (stage r (k+4)) 0x208796 = a+4 := by
    change reg (stage r (k+4)) 5 + (reg (stage r (k+4)) 12 <<< 3) + 0xfffffffffffffeb4 = _
    rw [s3.regs,s2.regs,s1.other 5 (by decide),s0.other 5 (by decide),
        s3.regs,s2.regs,s1.other 12 (by decide),s0.other 12 (by decide)]
    unfold a pollRecord
    rw [BitVec.add_assoc (reg (stage r k) 5 + _)]
    rfl
  have s4 := movzwlRexStep o s3.dest 0x42 (by decide) 3 (.sib 5 (some 12) 3 (.d32 0xfffffeb4))
    (by decide) rfl rfl b20878d addr rd4
  obtain ⟨s5,f⟩ := pollNetCmp o s4.dest
  have z : cc (stage r (k+6)) 5 = false := by
    rw [cc,f,condHolds_5,cmpSpec_ZF,lo,s4.other 0 (by decide),s3.regs,s2.regs,s1.other 0 (by decide),ax]
    rfl
  have s6 := cond8 o s5.dest 5 0x43 false z b20879b (by decide)
  have pre : Still r k (k+7) := ((st.trans s4.still).trans s5.still).trans s6.still
  have kept (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) (j3 : j ≠ 3) :
      reg (stage r (k+7)) j = reg (stage r k) j := by
    rw [s6.regs,s5.regs,s4.other j j3,s3.regs,s2.regs,s1.other j j1,s0.other j j0]
  have dis : reg (stage r (k+7)) 14 ≠ 0x20d210 ∨
      memLoad (r.state (k+7)).cpu.external 0x20d4d0 32 = 0 := by
    rw [kept 14 (by decide) (by decide) (by decide),stillMemLoadEq pre _ _ (by decide)]
    by_cases hp : reg (stage r k) 14 = 0x20d210
    · rw [hp] at deny
      exact Or.inr (deny.resolve_left (not_not_intro rfl))
    · exact Or.inl hp
  obtain ⟨l,cost,g⟩ := pollGuard o s6.dest dis
    (live.flow (P := fun _ => False) (.plain pre))
  have all := pre.trans g.still
  refine ⟨l,cost,⟨g.dest,g.nval,fun j j0 j1 j3 =>
    (g.keep j j0 j1 j3).trans (kept j j0 j1 j3),all,?_⟩,all.quiet⟩
  intro i ge lt
  by_cases hi : k+7 ≤ i
  · exact g.noCalls i hi lt
  have : i = k ∨ i = k+1 ∨ i = k+2 ∨ i = k+3 ∨ i = k+4 ∨ i = k+5 ∨ i = k+6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | rw [pcAt h] | rw [pcAt s0.dest] | rw [pcAt s1.dest] | rw [pcAt s2.dest] | rw [pcAt s3.dest] | rw [pcAt s4.dest] | rw [pcAt s5.dest]
  all_goals decide

theorem pollLimitCheck {depth : Nat} (o : Ordinary r)
    (a : Entering r k root 0x208680 ret depth) :
    Reached r (k+3) root (if 32 < (reg (stage r k) 2).toNat then 0x2088c5 else 0x208691) ∧
    reg (stage r (k+3)) 0 = 0xffffffffffffffea ∧
    (∀ j, j ≠ 0 → reg (stage r (k+3)) j = reg (stage r k) j) ∧ Still r k (k+3) := by
  have v : Changed r k root 0x208687 0 0xffffffffffffffea :=
    mov64Imm32Step o a.dest 0x48 0xc0 (by decide) rfl rfl 0xffffffea b208680
  obtain ⟨s,f⟩ := cmp64Imm8Step o v.dest 0x48 0xfa 32 (by decide) rfl rfl b208687
  have c : cc (stage r (k+2)) 7 = decide (32 < (reg (stage r k) 2).toNat) := by
    rw [cc,f,cmpSpec_ja]
    change decide (32 < (reg (stage r (k+1)) 2).toNat) = _
    rw [v.other 2 (by decide)]
  have t := cond32 o s.dest 7 0x234 _ c b20868b (by decide)
  have d := t.dest
  simp only [decide_eq_true_eq] at d
  refine ⟨d,(t.regs 0).trans ((s.regs 0).trans v.val),?_,v.still.trans (s.still.trans t.still)⟩
  intro j ne
  rw [t.regs,s.regs,v.other j ne]

theorem sysPoll_einval (o : Ordinary r) (a : Entering r k root 0x208680 ret 1)
    (many : 32 < (reg (stage r k) 2).toNat) :
    SyscallResult r k (k+4) root ret (reg (stage r k) 4) 0xffffffffffffffea (StackPart (reg (stage r k) 4)) := by
  obtain ⟨d,v,keep,st⟩ := pollLimitCheck o a
  rw [ite_eq_left many] at d
  have top := (a.stack.still st (keep 4 (by decide))).words.first
  rw [keep 4 (by decide)] at top
  have t := leave o d (keep 4 (by decide)) top a.low b2088c5
  refine ⟨t.dest,t.val,(t.other 0 (by decide)).trans v,?_,.plain (st.trans t.still)⟩
  intro j hj j4
  exact (t.other j j4).trans (keep j (by rintro rfl; exact (by decide : ¬callee 0) hj))

variable {fdBits : BitVec 32}

theorem pollOne_negative (o : Ordinary r) (h : Reached r k root 0x20877c)
    (slot : Cell (r.state k).cpu.external (pollRecord (stage r k)))
    (fd : memLoad (r.state k).cpu.external (pollRecord (stage r k)) 32 = fdBits)
    (neg : fdBits.msb = true) :
    Reached r (k+4) root 0x208760 ∧ reg (stage r (k+4)) 1 = 0 ∧
      Still r k (k+4) ∧ ∀ j, j ≠ 0 → j ≠ 1 → reg (stage r (k+4)) j = reg (stage r k) j := by
  let a := pollRecord (stage r k)
  have loA : 0x1200000 ≤ a.toNat := slot.lo
  have hiA : a.toNat + 8 ≤ 0x1600000 := slot.hi
  have rd : Backed (r.state k).cpu.external a 4 :=
    ⟨by omega,Nat.le_trans (by omega : a.toNat+4 ≤ 0x1600000) (by decide),
      fun j hj => slot.live j (by omega)⟩
  have s0 := ioLoad32 o h 0x42 (by decide) 0 (.sib 5 (some 12) 3 (.d32 0xfffffeb0))
    (by decide) rfl rfl b20877c rfl rd
  have ax : reg (stage r (k+1)) 0 = fdBits.setWidth 64 := by
    change memLoad (r.state k).cpu.external a 32 = fdBits at fd
    exact s0.val.trans (congrArg (fun w : BitVec 32 => w.setWidth 64) fd)
  have s1 := mov32Imm32Step o s0.dest 0xb9 (by unfold MovImmOpcode; decide) 0 b208784
  obtain ⟨s2,hsg⟩ := pollSign o s1.dest
  rw [lo,s1.other 0 (by decide),ax,lo_of_setWidth64,neg] at hsg
  have s3 := cond8 o s2.dest 8 0xd3 true hsg b20878b (by decide)
  have st : Still r k (k+4) := ((s0.still.trans s1.still).trans s2.still).trans s3.still
  refine ⟨s3.dest,?_,st,?_⟩
  · rw [s3.regs,s2.regs]; exact s1.val
  · intro j j0 j1; rw [s3.regs,s2.regs,s1.other j j1,s0.other j j0]

theorem pollOne_positive (o : Ordinary r) (h : Reached r k root 0x20877c)
    (slot : Cell (r.state k).cpu.external (pollRecord (stage r k)))
    (fd : memLoad (r.state k).cpu.external (pollRecord (stage r k)) 32 = fdBits)
    (neg : fdBits.msb = false) :
    Reached r (k+7) root (if fdBits = 0x400 then 0x20879d else 0x2087e0) ∧ reg (stage r (k+7)) 0 = fdBits.setWidth 64 ∧
    reg (stage r (k+7)) 3 = (memLoad (r.state k).cpu.external (pollRecord (stage r k)+4) 16).setWidth 64 ∧
    Still r k (k+7) ∧ ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 3 → reg (stage r (k+7)) j = reg (stage r k) j := by
  let a := pollRecord (stage r k)
  have loA : 0x1200000 ≤ a.toNat := slot.lo
  have hiA : a.toNat + 8 ≤ 0x1600000 := slot.hi
  have rd : Backed (r.state k).cpu.external a 4 :=
    ⟨by omega,Nat.le_trans (by omega : a.toNat+4 ≤ 0x1600000) (by decide),
      fun j hj => slot.live j (by omega)⟩
  have s0 := ioLoad32 o h 0x42 (by decide) 0 (.sib 5 (some 12) 3 (.d32 0xfffffeb0))
    (by decide) rfl rfl b20877c rfl rd
  have ax : reg (stage r (k+1)) 0 = fdBits.setWidth 64 := by
    change memLoad (r.state k).cpu.external a 32 = fdBits at fd
    exact s0.val.trans (congrArg (fun w : BitVec 32 => w.setWidth 64) fd)
  have s1 := mov32Imm32Step o s0.dest 0xb9 (by unfold MovImmOpcode; decide) 0 b208784
  obtain ⟨s2,hsg⟩ := pollSign o s1.dest
  rw [lo,s1.other 0 (by decide),ax,lo_of_setWidth64,neg] at hsg
  have s3 := cond8 o s2.dest 8 0xd3 false hsg b20878b (by decide)
  have st : Still r k (k+4) := ((s0.still.trans s1.still).trans s2.still).trans s3.still
  have h4 : (a+4).toNat = a.toNat+4 := small_add (a := a) (i := 4) (by omega)
  have rd4 : Backed (r.state (k+4)).cpu.external (a+4) 2 := by
    refine ⟨by omega,Nat.le_trans (by omega : (a+4).toNat+2 ≤ 0x1600000) (by decide),?_⟩
    intro j hj
    have e : a+4+BitVec.ofNat 64 j = a+BitVec.ofNat 64 (4+j) := by
      rw [BitVec.add_assoc,BitVec.ofNat_add]
      rfl
    rw [e,st.frame _ (by rw [small_add (by omega)]; omega)]
    exact slot.live _ (by omega)
  have addr : (AddrMode.sib 5 (some 12) 3 (.d32 0xfffffeb4)).addr (stage r (k+4)) 0x208796 = a+4 := by
    change reg (stage r (k+4)) 5 + (reg (stage r (k+4)) 12 <<< 3) + 0xfffffffffffffeb4 = _
    rw [s3.regs,s2.regs,s1.other 5 (by decide),s0.other 5 (by decide),
        s3.regs,s2.regs,s1.other 12 (by decide),s0.other 12 (by decide)]
    unfold a pollRecord
    rw [BitVec.add_assoc (reg (stage r k) 5 + _)]
    rfl
  have s4 := movzwlRexStep o s3.dest 0x42 (by decide) 3 (.sib 5 (some 12) 3 (.d32 0xfffffeb4))
    (by decide) rfl rfl b20878d addr rd4
  obtain ⟨s5,f⟩ := pollNetCmp o s4.dest
  have z : cc (stage r (k+6)) 5 = !(fdBits == 0x400) := by
    rw [cc,f,condHolds_5,cmpSpec_ZF,lo,s4.other 0 (by decide),s3.regs,s2.regs,s1.other 0 (by decide),ax]
    rw [lo_of_setWidth64]
  have s6 := cond8 o s5.dest 5 0x43 _ z b20879b (by decide)
  have pre : Still r k (k+7) := ((st.trans s4.still).trans s5.still).trans s6.still
  have kept (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) (j3 : j ≠ 3) :
      reg (stage r (k+7)) j = reg (stage r k) j := by
    rw [s6.regs,s5.regs,s4.other j j3,s3.regs,s2.regs,s1.other j j1,s0.other j j0]
  refine ⟨?_,?_,?_,pre,kept⟩
  · have pc := s6.dest
    by_cases net : fdBits = 0x400
    · rw [beq_iff_eq.mpr net] at pc; rw [ite_eq_left net]; exact pc
    · rw [beq_eq_false_iff_ne.mpr net] at pc; rw [ite_eq_right net]; exact pc
  · rw [s6.regs,s5.regs,s4.other 0 (by decide),s3.regs,s2.regs,s1.other 0 (by decide),ax]
  · rw [s6.regs,s5.regs]; refine s4.val.trans ?_
    rw [stillMemLoadEq st _ _ (by omega)]

theorem pollOne_nonNetwork (o : Ordinary r) (h : Reached r k root 0x20877c)
    (slot : Cell (r.state k).cpu.external (pollRecord (stage r k)))
    (fd : memLoad (r.state k).cpu.external (pollRecord (stage r k)) 32 = fdBits)
    (neg : fdBits.msb = false) (ordinaryFd : fdBits ≠ 0x400) :
    Reached r (k+7) root 0x2087e0 ∧ reg (stage r (k+7)) 0 = fdBits.setWidth 64 ∧
    reg (stage r (k+7)) 3 = (memLoad (r.state k).cpu.external (pollRecord (stage r k)+4) 16).setWidth 64 ∧
    Still r k (k+7) ∧ ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 3 → reg (stage r (k+7)) j = reg (stage r k) j := by
  have z := pollOne_positive o h slot fd neg
  rw [ite_eq_right ordinaryFd] at z
  exact z

theorem pollInvalid (o : Ordinary r) (h : Reached r k root 0x2087fa) :
    Reached r (k+5) root 0x208760 ∧ reg (stage r (k+5)) 1 = 32 ∧ Still r k (k+5) ∧
    ∀ j, j ≠ 1 → j ≠ 2 → reg (stage r (k+5)) j = reg (stage r k) j := by
  have a : Changed r k root 0x2087fc 2 0 := xor32SelfStep o h 0xd2 rfl rfl b2087fa
  have b := jump8 o a.dest 0x10 b2087fc (by decide)
  have c := mov32Imm32Step o b.dest 0xb9 (by unfold MovImmOpcode; decide) 32 b20880e
  obtain ⟨d,z⟩ := test8SelfStep o c.dest 0xd2 rfl (by decide) (by decide) rfl b208813
  have eq : cc (stage r (k+4)) 4 = true := by
    rw [z]; change decide ((reg (stage r (k+3)) 2).setWidth 8 = 0) = true
    rw [c.other 2 (by decide),b.regs,a.val]; decide
  have e := cond32 o d.dest 4 0xffffff45 true eq b208815 (by decide)
  refine ⟨e.dest,?_,(((a.still.trans b.still).trans c.still).trans d.still).trans e.still,?_⟩
  · exact (e.regs 1).trans ((d.regs 1).trans c.val)
  · intro j j1 j2; rw [e.regs,d.regs,c.other j j1,b.regs,a.other j j2]

theorem pollOne_out_of_range (o : Ordinary r) (h : Reached r k root 0x20877c)
    (slot : Cell (r.state k).cpu.external (pollRecord (stage r k)))
    (fd : memLoad (r.state k).cpu.external (pollRecord (stage r k)) 32 = fdBits)
    (neg : fdBits.msb = false) (ordinaryFd : fdBits ≠ 0x400) (high : 31 < fdBits.toNat) :
    Reached r (k+14) root 0x208760 ∧ reg (stage r (k+14)) 1 = 32 ∧ Still r k (k+14) ∧
    ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 3 → reg (stage r (k+14)) j = reg (stage r k) j := by
  obtain ⟨loc,ax,_,pre,keep⟩ := pollOne_nonNetwork o h slot fd neg ordinaryFd
  obtain ⟨cmp,f⟩ := cmp32Imm8Step o loc 0xf8 31 rfl rfl b2087e0
  have z : cc (stage r (k+8)) 7 = true := by
    rw [cc,f,cmpSpec_ja]
    change decide (31 < ((reg (stage r (k+7)) 0).setWidth 32).toNat) = true
    rw [ax,lo_of_setWidth64,decide_eq_true high]
  have jmp := cond8 o cmp.dest 7 0x15 true z b2087e3 (by decide)
  obtain ⟨dest,flag,st,preserve⟩ := pollInvalid o jmp.dest
  refine ⟨dest,flag,((pre.trans cmp.still).trans jmp.still).trans st,?_⟩
  intro j j0 j1 j2 j3
  rw [preserve j j1 j2,jmp.regs,cmp.regs,keep j j0 j1 j3]

theorem sysPoll_clock_gate {tmo : BitVec 32} (o : Ordinary r) (h : Reached r k root 0x20886a)
    (rd : Backed (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffc0) 4)
    (val : memLoad (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffc0) 32 = tmo) :
    ∃ l, (l = k+2 ∨ l = k+4) ∧ Still r k l ∧
      (∀ j, reg (stage r l) j = reg (stage r k) j) ∧
      Reached r l root (if tmo ≠ 0 ∧ reg (stage r k) 15 = 0 then 0x208875 else 0x20888f) := by
  obtain ⟨a,f⟩ := cmpMem32LowStep o h (.base 5 (.d8 0xc0)) (by decide) rfl rfl 0 b20886a rfl rd
  have z : cc (stage r (k+1)) 4 = (tmo == 0) := by
    rw [cc,f,condHolds_4,cmpSpec_ZF]
    change (memLoad (r.state k).cpu.external (reg (stage r k) 5 + 0xffffffffffffffc0) 32 == 0) = _
    rw [val]
  have b := cond8 o a.dest 4 0x1f _ z b20886e (by decide)
  by_cases eq : tmo = 0
  · refine ⟨k+2,.inl rfl,a.still.trans b.still,fun j => (b.regs j).trans (a.regs j),?_⟩
    rw [ite_eq_right (fun v => v.1 eq)]
    have loc := b.dest; rw [eq,beq_self_eq_true] at loc; exact loc
  · have loc := b.dest; rw [beq_eq_false_iff_ne.mpr eq] at loc
    have loc' : Reached r (k+2) root 0x208870 := loc
    obtain ⟨c,f',_⟩ := test64SelfStep o loc' 0x4d 0xff (by decide) rfl rfl b208870
    have nz : cc (stage r (k+3)) 5 = !(decide (reg (stage r k) 15 = 0)) := by
      change cc (stage r (k+3)) 4 = decide (reg (stage r (k+2)) 15 = 0) at f'
      rw [b.regs,a.regs] at f'
      rw [←f',cc,cc,condHolds_5,condHolds_4]
    have d := cond8 o c.dest 5 0x1a _ nz b208873 (by decide)
    refine ⟨k+4,.inr rfl,((a.still.trans b.still).trans c.still).trans d.still,
      fun j => by rw [d.regs,c.regs,b.regs,a.regs],?_⟩
    have last := d.dest
    by_cases ready : reg (stage r k) 15 = 0
    · rw [ite_eq_left ⟨eq,ready⟩]; rw [decide_eq_true ready] at last; exact last
    · rw [ite_eq_right (fun v => ready v.2)]; rw [decide_eq_false ready] at last; exact last

theorem pollDl (o : Ordinary r) (h : Reached r k root p)
    (bs : Slice p [0xb2,0x01]) :
    Changed r k root (p+2) 2 (mergeGPR 8 1 (reg (stage r k) 2)) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+2)
    (mov_r8_imm8_effect_step p 0xb2 (by decide) 1)
    (mov_r8_imm8_effect_exact p 0xb2 (by decide) 1) h.pc bs rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem pollOr (o : Ordinary r) (h : Reached r k root p)
    (bs : Slice p [0x83,0xcb,0x18]) :
    Changed r k root (p+3) 3 ((lo (stage r k) 3 ||| 24).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+3)
    (or_r32_imm8_effect_step p 0xcb 24 rfl rfl)
    (or_r32_imm8_effect_exact p 0xcb 24 rfl rfl) h.pc bs rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

private theorem pollAnd (o : Ordinary r) (h : Reached r k root p)
    (bs : Slice p [0x21,0xcb]) :
    Changed r k root (p+2) 3 ((lo (stage r k) 3 &&& lo (stage r k) 1).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+2)
    (and_r32_r32_effect_step p 0xcb rfl)
    (and_r32_r32_effect_exact p 0xcb rfl) h.pc bs rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

private theorem pollCmov (o : Ordinary r) (h : Reached r k root p)
    (bs : Slice p [0x0f,0x45,0xca]) :
    Changed r k root (p+3) 1 ((if cc (stage r k) 5 then lo (stage r k) 2 else lo (stage r k) 1).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+3)
    (cmov_r32_r32_effect_step p 5 0xca rfl (cc (stage r k) 5))
    (cmov_r32_r32_effect_exact p 5 0xca rfl (cc (stage r k) 5)) ⟨h.pc,rfl⟩ bs rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem pollShl (o : Ordinary r) (h : Reached r k root p)
    (bs : Slice p [0xc1,0xe1,0x02]) :
    Changed r k root (p+3) 1 ((lo (stage r k) 1 <<< 2).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+3)
    (shl_r32_imm8_effect_step p 0xe1 2 rfl rfl)
    (shl_r32_imm8_effect_exact p 0xe1 2 rfl rfl) h.pc bs rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem pollSbb (o : Ordinary r) (h : Reached r k root p)
    (bs : Slice p [0x49,0x83,0xdf,0xff]) :
    Changed r k root (p+4) 15 (reg (stage r k) 15 - (0xffffffffffffffff + num (flags (stage r k)).CF.toNat)) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+4)
    (sbb_r64_imm8_effect_step p 0x49 0xdf 0xff (flags (stage r k)).CF (by decide) rfl rfl)
    (sbb_r64_imm8_effect_exact p 0x49 0xdf 0xff (flags (stage r k)).CF (by decide) rfl rfl) ⟨h.pc,rfl⟩ bs rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

theorem pollAdd (o : Ordinary r) (h : Reached r k root p)
    (bs : Slice p [0x48,0x01,0xc1]) :
    Changed r k root (p+3) 1 (reg (stage r k) 1 + reg (stage r k) 0) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+3)
    (add_r64_r64_effect_step p 0x48 0xc1 (by decide) rfl)
    (add_r64_r64_effect_exact p 0x48 0xc1 (by decide) rfl) h.pc bs rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

theorem pollRetval (o : Ordinary r) (h : Reached r k root p)
    (bs : Slice p [0x49,0x0f,0x44,0xc7]) :
    Changed r k root (p+4) 0 (if cc (stage r k) 4 then reg (stage r k) 15 else reg (stage r k) 0) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+4)
    (cmov_r64_r64_effect_step p 4 0x49 (by decide) 0xc7 rfl (cc (stage r k) 4))
    (cmov_r64_r64_effect_exact p 4 0x49 (by decide) 0xc7 rfl (cc (stage r k) 4)) ⟨h.pc,rfl⟩ bs rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

variable {a : Word}
private theorem pollCmpFull (o : Ordinary r) (h : Reached r k root p)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0) (imm : BitVec 32)
    (part : Slice p (0x81 :: am.modrm 7 :: (am.tail ++ immBytes 32 imm)))
    (eq : am.addr (stage r k) (p + num (6 + am.tail.length)) = a)
    (rd : Backed (r.state k).cpu.external a 4) :
    Retained r k root (p + num (6 + am.tail.length)) ∧
    flags (stage r (k + 1)) =
      cmpSpec (memLoad (r.state k).cpu.external a 32) (imm.signExtend 32) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  rw [← eq] at rd ⊢
  have b := rd.busData
  let addr := am.addr (stage r k) (p + num (6 + am.tail.length))
  obtain ⟨t, step, e⟩ := plain h (p + num (6 + am.tail.length))
    (cmp_m32_imm32_effect_step_data p am hv hx hb imm)
    (cmp_m32_imm32_effect_exact_data p am hv hx hb imm) ⟨h.pc, b.limit, b⟩ part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl), ?_⟩
  rw [(Fetched.result step o).next o]
  have z : flags t = cmpSpec (memLoad (stage r k).external addr 32) (imm.signExtend 32) := exactFlags e.flags
  change flags t = _
  rw [z, Backed.load (n := 32) b, stage_ram]

variable {idx : Fin 128} {pipe : Fin 16} {events v : BitVec 32}

def pollMask (events raw : BitVec 32) := (events ||| 0x18) &&& raw

def pollReadBits (count writers : BitVec 32) : BitVec 32 :=
  (if count = 0 then 0 else 1) + (if writers = 0 then 16 else 0)

def pollWriteBits (count readers : BitVec 32) : BitVec 32 :=
  if readers = 0 then 8 else if count.toNat < 4096 then 4 else 0

structure PollOne (r : KernelRun) (k l : Nat) (root : Word) (v : BitVec 32) : Prop where
  dest : Reached r l root 0x208760
  val : reg (stage r l) 1 = v.setWidth 64
  flow : Flow r k l (StackPart (reg (stage r k) 4))
  keep : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 3 → reg (stage r l) j = reg (stage r k) j

theorem PollOne.pre {m : Nat} (h : PollOne r l m root v)
    (fl : Flow r k l (StackPart (reg (stage r k) 4)))
    (pres : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 3 → reg (stage r l) j = reg (stage r k) j) :
    PollOne r k m root v := by
  have final := h.flow
  rw [pres 4 (by decide) (by decide) (by decide) (by decide)] at final
  exact ⟨h.dest,h.val,fl.trans final,fun j a b c d => (h.keep j a b c d).trans (pres j a b c d)⟩

theorem pollApply (o : Ordinary r) (h : Reached r k root 0x208759)
    (ev : lo (stage r k) 3 = events) (raw : lo (stage r k) 1 = v) :
    PollOne r k (k+3) root (pollMask events v) := by
  have s0 := pollOr o h b208759
  have s1 := pollAnd o s0.dest b20875c
  have s2 : Changed r (k+2) root 0x208760 1 ((lo (stage r (k+2)) 3).setWidth 64) :=
    mov32RRStep o s1.dest 0xd9 rfl b20875e
  refine ⟨s2.dest,?_,.plain ((s0.still.trans s1.still).trans s2.still),?_⟩
  · rw [s2.val,lo,s1.val,lo_of_setWidth64,lo,s0.val,lo_of_setWidth64,ev,lo,s0.other 1 (by decide),←lo,raw]
    rfl
  · intro j _ j1 _ j3; rw [s2.other j j1,s1.other j j3,s0.other j j3]

private theorem pollPipeAddr (o : Ordinary r) (h : Reached r k root p)
    (ax : reg (stage r k) 0 = ofileAddr idx) (live : LiveTables (r.state k).cpu.external)
    (link : (ofileIdx (r.state k).cpu.external idx).toNat = pipe.val)
    (bs : Slice p [0x8b,0x40,8]) (bs' : Slice (p+3) [0x48,0x69,0xc0,0x18,0x10,0,0]) :
    Reached r (k+2) root (p+3+7) ∧ reg (stage r (k+2)) 0 = num (4120*pipe.val) ∧
    Still r k (k+2) ∧ ∀ j, j ≠ 0 → reg (stage r (k+2)) j = reg (stage r k) j := by
  have bd := ofileAddr_bounds idx
  have off := ofile8_toNat idx
  have s0 := load32LowStep (a := ofileAddr idx+8) o h 0 (.base 0 (.d8 8)) (by decide) rfl rfl bs
    (by change reg (stage r k) 0 + 8 = _; rw [ax]) (live.backed (by omega) (by omega))
  have s1 := imul64Imm32Step o s0.dest 0x48 0xc0 (by decide) rfl 0x1018 bs'
  have v0 : reg (stage r (k+1)) 0 = num pipe.val := by
    refine s0.val.trans ?_
    rw [num_word_eq_memLoad32]
    change (ofileIdx (r.state k).cpu.external idx).setWidth 64 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,link,num,BitVec.toNat_ofNat]
  refine ⟨s1.dest,?_,s0.still.trans s1.still,fun j ne => (s1.other j ne).trans (s0.other j ne)⟩
  refine s1.val.trans ?_
  change BitVec.ofInt 64 ((reg (stage r (k+1)) 0).toInt * ((0x1018#32).signExtend 64).toInt) = _
  rw [v0,pipe_imul_stride]

theorem pollLow (fl : Flow r k l (StackPart sp)) (hi : a.toNat+4 ≤ 0x1200000) :
    memLoad (r.state l).cpu.external a 32 = memLoad (r.state k).cpu.external a 32 :=
  flowMemLoadEq fl a 32 (by omega) (fun j lt hit => by
    have addr := small_add (a := a) (i := j) (by omega)
    have := hit.1; omega)

private theorem pollReadCalc (c w : BitVec 32) :
    let x := mergeGPR 8 (if !(c == 0) then 1#8 else 0#8) 0
    (if !(w == 0) then x.setWidth 32 else (((x + 16).setWidth 32).setWidth 64).setWidth 32) =
      pollReadBits c w := by
  by_cases hc : c = 0
  · by_cases hw : w = 0
    · rw [hc,hw]; decide
    · rw [hc,beq_eq_false_iff_ne.mpr hw,pollReadBits,ite_eq_right hw]; decide
  · by_cases hw : w = 0
    · rw [hw,beq_eq_false_iff_ne.mpr hc,pollReadBits,ite_eq_right hc]; decide
    · rw [beq_eq_false_iff_ne.mpr hc,beq_eq_false_iff_ne.mpr hw,pollReadBits,ite_eq_right hc,ite_eq_right hw]
      decide

theorem pollOne_pipeR (o : Ordinary r) (h : Reached r k root 0x208835)
    (ax : reg (stage r k) 0 = ofileAddr idx) (live : LiveTables (r.state k).cpu.external)
    (link : (ofileIdx (r.state k).cpu.external idx).toNat = pipe.val) (ev : lo (stage r k) 3 = events) :
    PollOne r k (k+12) root (pollMask events
      (pollReadBits (pipeCount (r.state k).cpu.external pipe) (pipeWriters (r.state k).cpu.external pipe))) := by
  obtain ⟨pc,off,st,keep⟩ := pollPipeAddr o h ax live link b208835 b208838
  have bd := pipeAddr_bounds pipe
  have hc := pipe16_toNat pipe
  have hw := pipe8_toNat pipe
  have a : Changed r (k+2) root 0x208841 2 0 := xor32SelfStep o pc 0xd2 rfl rfl b20883f
  have st3 := st.trans a.still
  have ad : (AddrMode.base 0 (.d32 0x212970)).addr (stage r (k+3)) 0x208848 = pipeAddr pipe+16 := by
    change reg (stage r (k+3)) 0 + 0x212970 = _
    rw [a.other 0 (by decide),off]; exact pipe_field_addr pipe 16 (by decide)
  obtain ⟨b,f⟩ := cmpMem32LowStep o a.dest (.base 0 (.d32 0x212970)) (by decide) rfl rfl 0 b208841 ad
    ((live.flow (P := fun _ => False) (.plain st3)).backed (by omega) (by omega))
  have nz : cc (stage r (k+4)) 5 = !(pipeCount (r.state k).cpu.external pipe == 0) := by
    rw [cc,f,condHolds_5,cmpSpec_ZF,stillMemLoadEq st3 _ _ (by omega)]; rfl
  have c : Changed r (k+4) root 0x20884b 2
      (mergeGPR 8 (if !(pipeCount (r.state k).cpu.external pipe == 0) then 1#8 else 0#8) (reg (stage r (k+4)) 2)) :=
    setccStep o b.dest 5 0xc2 rfl (by decide) _ nz b208848
  have d : Changed r (k+5) root 0x20884e 1 (((reg (stage r (k+5)) 2 + 16).setWidth 32).setWidth 64) :=
    lea32Step o c.dest 1 (.base 2 (.d8 16)) (by decide) rfl rfl b20884b
  have s6 := (st3.trans b.still).trans (c.still.trans d.still)
  have ad' : (AddrMode.base 0 (.d32 0x212968)).addr (stage r (k+6)) 0x208855 = pipeAddr pipe+8 := by
    change reg (stage r (k+6)) 0 + 0x212968 = _
    rw [d.other 0 (by decide),c.other 0 (by decide),b.regs,a.other 0 (by decide),off]
    exact pipe_field_addr pipe 8 (by decide)
  obtain ⟨e,f'⟩ := cmpMem32LowStep o d.dest (.base 0 (.d32 0x212968)) (by decide) rfl rfl 0 b20884e ad'
    ((live.flow (P := fun _ => False) (.plain s6)).backed (by omega) (by omega))
  have nz' : cc (stage r (k+7)) 5 = !(pipeWriters (r.state k).cpu.external pipe == 0) := by
    rw [cc,f',condHolds_5,cmpSpec_ZF,stillMemLoadEq s6 _ _ (by omega)]; rfl
  have g := pollCmov o e.dest b208855
  have j := jump32 o g.dest 0xfffffefc b208858 (by decide)
  have pre (i : BitVec 5) (j0 : i ≠ 0) (j1 : i ≠ 1) (j2 : i ≠ 2) :
      reg (stage r (k+9)) i = reg (stage r k) i := by
    rw [j.regs,g.other i j1,e.regs,d.other i j1,c.other i j2,b.regs,a.other i j2,keep i j0]
  have last := pollApply (events := events) (v := pollReadBits (pipeCount (r.state k).cpu.external pipe)
    (pipeWriters (r.state k).cpu.external pipe)) o j.dest
    (by rw [lo,pre 3 (by decide) (by decide) (by decide)]; exact ev) (by
      rw [lo,j.regs,g.val,nz',lo_of_setWidth64,lo,lo,e.regs,e.regs,d.val,d.other 2 (by decide),c.val,b.regs,a.val]
      exact pollReadCalc _ _)
  exact last.pre (.plain ((s6.trans e.still).trans (g.still.trans j.still))) (fun i j0 j1 j2 _ => pre i j0 j1 j2)

theorem pollOne_pipeW (o : Ordinary r) (h : Reached r k root 0x208730)
    (ax : reg (stage r k) 0 = ofileAddr idx) (live : LiveTables (r.state k).cpu.external)
    (link : (ofileIdx (r.state k).cpu.external idx).toNat = pipe.val) (ev : lo (stage r k) 3 = events) :
    ∃ l, PollOne r k l root (pollMask events
      (pollWriteBits (pipeCount (r.state k).cpu.external pipe) (pipeReaders (r.state k).cpu.external pipe))) := by
  obtain ⟨pc,off,st,keep⟩ := pollPipeAddr o h ax live link b208730 b208733
  have bd := pipeAddr_bounds pipe
  have hc := pipe16_toNat pipe
  have hr := pipe4_toNat pipe
  have ad : (AddrMode.base 0 (.d32 0x212964)).addr (stage r (k+2)) 0x208741 = pipeAddr pipe+4 := by
    change reg (stage r (k+2)) 0 + 0x212964 = _
    rw [off]; exact pipe_field_addr pipe 4 (by decide)
  obtain ⟨a,f⟩ := cmpMem32LowStep o pc (.base 0 (.d32 0x212964)) (by decide) rfl rfl 0 b20873a ad
    ((live.flow (P := fun _ => False) (.plain st)).backed (by omega) (by omega))
  have st3 := st.trans a.still
  have z : cc (stage r (k+3)) 4 = (pipeReaders (r.state k).cpu.external pipe == 0) := by
    rw [cc,f,condHolds_4,cmpSpec_ZF,stillMemLoadEq st _ _ (by omega)]; rfl
  have b := cond32 o a.dest 4 0x116 _ z b208741 (by decide)
  have pre (i : BitVec 5) (j0 : i ≠ 0) : reg (stage r (k+4)) i = reg (stage r k) i := by
    rw [b.regs,a.regs,keep i j0]
  have front : Flow r k (k+4) (StackPart (reg (stage r k) 4)) := .plain (st3.trans b.still)
  have pc' := b.dest
  unfold pollWriteBits
  by_cases gone : pipeReaders (r.state k).cpu.external pipe = 0
  · rw [ite_eq_left gone]; rw [beq_iff_eq.mpr gone] at pc'
    have v : Changed r (k+4) root 0x208862 1 8 :=
      mov32Imm32Step o pc' 0xb9 (by unfold MovImmOpcode; decide) 8 b20885d
    have j := jump32 o v.dest 0xfffffef2 b208862 (by decide)
    have last := pollApply (events := events) (v := 8) o j.dest
      (by rw [lo,j.regs,v.other 3 (by decide),pre 3 (by decide)]; exact ev)
      (by rw [lo,j.regs]; exact congrArg (BitVec.setWidth 32) v.val)
    refine ⟨_,last.pre (front.trans (.plain (v.still.trans j.still))) ?_⟩
    intro i j0 j1 _ _
    rw [j.regs,v.other i j1,pre i j0]
  rw [ite_eq_right gone]; rw [beq_eq_false_iff_ne.mpr gone] at pc'
  have c : Changed r (k+4) root 0x208749 1 0 := xor32SelfStep o pc' 0xc9 rfl rfl b208747
  have fl5 := front.trans (.plain c.still)
  have eq : (AddrMode.base 0 (.d32 0x212970)).addr (stage r (k+5)) 0x208753 = pipeAddr pipe+16 := by
    change reg (stage r (k+5)) 0 + 0x212970 = _
    rw [c.other 0 (by decide),b.regs,a.regs,off]
    exact pipe_field_addr pipe 16 (by decide)
  obtain ⟨d,fd⟩ := pollCmpFull o c.dest (.base 0 (.d32 0x212970)) (by decide) rfl rfl 4096 b208749 eq
    ((live.flow fl5).backed (by omega) (by omega))
  have lt : cc (stage r (k+6)) 2 = decide ((pipeCount (r.state k).cpu.external pipe).toNat < 4096) := by
    rw [cc,fd,condHolds_2,Refine.cmpSpec_CF,pollLow fl5 (by omega)]; rfl
  have e : Changed r (k+6) root 0x208756 1 (mergeGPR 8
      (if decide ((pipeCount (r.state k).cpu.external pipe).toNat < 4096) then 1#8 else 0#8)
      (reg (stage r (k+6)) 1)) := setccStep o d.dest 2 0xc1 rfl (by decide) _ lt b208753
  have g := pollShl o e.dest b208756
  have kept (i : BitVec 5) (j0 : i ≠ 0) (j1 : i ≠ 1) : reg (stage r (k+8)) i = reg (stage r k) i := by
    rw [g.other i j1,e.other i j1,d.regs,c.other i j1,pre i j0]
  have last := pollApply (events := events)
    (v := if (pipeCount (r.state k).cpu.external pipe).toNat < 4096 then 4 else 0) o g.dest
    (by rw [lo,kept 3 (by decide) (by decide)]; exact ev) (by
      rw [lo,g.val,lo_of_setWidth64,lo,e.val,d.regs,c.val]
      by_cases space : (pipeCount (r.state k).cpu.external pipe).toNat < 4096
      · rw [decide_eq_true space,ite_eq_left space]; rfl
      · rw [decide_eq_false space,ite_eq_right space]; rfl)
  exact ⟨_,last.pre (fl5.trans (.plain ((d.still.trans e.still).trans g.still))) (fun i j0 j1 _ _ => kept i j0 j1)⟩

end JobChannel.HTTPS.Agent.Low
