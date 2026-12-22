import Harness.Proofs.ForkFrames
import X86Proofs.Instructions.Cmp.Generated.MImm32.Triple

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
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes
variable {p a : Word} {depth : Nat}

private theorem cmpPidStep (o : Ordinary r) (h : Reached r k root p)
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

def nextPid (m : Ram) := memLoad m 0x20d1f4 32

theorem sys_fork_test (o : Ordinary r) (h : Reached r k root 0x2013f0)
    (di : reg (stage r k) 7 = Roles.procAddr slot) (live : LiveTables (r.state k).cpu.external) :
    Retained r (k+1) root (if canFork (r.state k).cpu.external slot = 0 then 0x2015d4 else 0x2013fd) ∧
    Retained r k root 0x2013f7 := by
  have ha : (Roles.procAddr slot + 712).toNat = _ := procOffset slot 712 (by decide)
  have eq : (AddrMode.base 7 (.d32 712)).addr (stage r k) (0x2013f0 + num (3+4)) =
      Roles.procAddr slot + 712 := by
    change reg (stage r k) 7 + (712#32).signExtend 64 = _
    rw [di]; rfl
  obtain ⟨t, f⟩ := cmpMem32LowStep o h (.base 7 (.d32 712)) (by decide) rfl rfl 0 b2013f0
    eq (live.backed (by omega) (by omega))
  have z : cc (stage r (k+1)) 4 = decide (canFork (r.state k).cpu.external slot = 0) := by
    rw [cc, f, condHolds_4, cmpSpec_ZF]
    exact beq_zero_eq_decide _
  have b := cond32 o t.dest 4 0x1d7 _ z b2013f7 (by decide)
  simp only [decide_eq_true_eq] at b
  exact ⟨b, t⟩

theorem stackTop (fl : Flow r k l (StackPart sp)) (top : Contains (r.state k).cpu.external sp ret) :
    Contains (r.state l).cpu.external sp ret := by
  apply flowContains fl top
  intro j hj h
  have := top.hi
  have := small_add (a := sp) (i := j) (by omega)
  have := h.2; omega

theorem sys_fork_eperm (o : Ordinary r) (h : Reached r k root 0x2013f0)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32)
    (di : reg (stage r k) 7 = Roles.procAddr slot) (live : LiveTables (r.state k).cpu.external)
    (deny : canFork (r.state k).cpu.external slot = 0) :
    SyscallResult r k (k+4) root ret sp 0xffffffffffffffff (StackPart sp) := by
  obtain ⟨b,t⟩ := sys_fork_test o h di live
  rw [ite_eq_left deny] at b
  have st := t.still.trans b.still
  have p := (b.regs 4).trans ((t.regs 4).trans ptr)
  have v : Changed r (k+2) root 0x2015db 0 0xffffffffffffffff :=
    Trap.mov64Imm32Step o b.dest 0x48 0xc0 (by decide) rfl rfl 0xffffffff b2015d4
  have allFl : Flow r k (k+3) (StackPart sp) := .plain (st.trans v.still)
  have e := leave o v.dest ((v.other 4 (by decide)).trans p) (stackTop allFl top) low b2015db
  refine ⟨e.dest, e.val, (e.other 0 (by decide)).trans v.val, ?_, allFl.trans (.plain e.still)⟩
  intro j hc ne
  have j0 : j ≠ 0 := by rintro rfl; exact (by decide : ¬ callee 0) hc
  rw [e.other j ne, v.other j j0, b.regs, t.regs]

theorem sys_fork_pid_check (o : Ordinary r) (h : Reached r k root 0x2013f0)
    (di : reg (stage r k) 7 = Roles.procAddr slot) (live : LiveTables (r.state k).cpu.external)
    (ok : canFork (r.state k).cpu.external slot ≠ 0) :
    Reached r (k+5) root (if 0x7ffffffe < (nextPid (r.state k).cpu.external).toNat then 0x2015db else 0x201414) ∧
    reg (stage r (k+5)) 0 = 0xfffffffffffffff5 ∧
    (∀ j, j ≠ 0 → reg (stage r (k+5)) j = reg (stage r k) j) ∧
    Flow r k (k+5) (StackPart sp) := by
  obtain ⟨b,t⟩ := sys_fork_test o h di live
  rw [ite_eq_right ok] at b
  have st := t.still.trans b.still
  have v : Changed r (k+2) root 0x201404 0 0xfffffffffffffff5 :=
    Trap.mov64Imm32Step o b.dest 0x48 0xc0 (by decide) rfl rfl 0xfffffff5 b2013fd
  have allFl : Flow r k (k+3) (StackPart sp) := .plain (st.trans v.still)
  have eq : (AddrMode.rip 0xbde6).addr (stage r (k+3)) (0x201404 + num (6+4)) = 0x20d1f4 := rfl
  obtain ⟨u, f⟩ := cmpPidStep o v.dest (.rip 0xbde6) (by decide) rfl rfl 0x7ffffffe b201404 eq
    ((live.flow allFl).backed (by decide) (by decide))
  have pid := stillMemLoadEq (st.trans v.still) 0x20d1f4 32 (by decide)
  have ja : cc (stage r (k+4)) 7 = decide (0x7ffffffe < (nextPid (r.state k).cpu.external).toNat) := by
    rw [cc, f, cmpSpec_ja, pid]; rfl
  have br := cond32 o u.dest 7 0x1c7 _ ja b20140e (by decide)
  have dest := br.dest
  simp only [decide_eq_true_eq] at dest
  refine ⟨dest, (br.regs 0).trans ((u.regs 0).trans v.val), ?_, allFl.trans (.plain (u.still.trans br.still))⟩
  intro j ne
  rw [br.regs, u.regs, v.other j ne, b.regs, t.regs]

theorem sys_fork_pid_eagain (o : Ordinary r) (h : Reached r k root 0x2013f0)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (low : ret.toNat < 2^32)
    (di : reg (stage r k) 7 = Roles.procAddr slot) (live : LiveTables (r.state k).cpu.external)
    (ok : canFork (r.state k).cpu.external slot ≠ 0)
    (full : 0x7fffffff ≤ (nextPid (r.state k).cpu.external).toNat) :
    SyscallResult r k (k+6) root ret sp 0xfffffffffffffff5 (StackPart sp) := by
  obtain ⟨d, val, keep, fl⟩ := sys_fork_pid_check (sp := sp) o h di live ok
  rw [ite_eq_left (by omega)] at d
  have e := leave o d ((keep 4 (by decide)).trans ptr) (stackTop fl top) low b2015db
  refine ⟨e.dest, e.val, (e.other 0 (by decide)).trans val, ?_, fl.trans (.plain e.still)⟩
  intro j hc ne
  exact (e.other j ne).trans (keep j (by rintro rfl; exact (by decide : ¬ callee 0) hc))

theorem sys_execve_gate (o : Ordinary r) (h : Reached r k root 0x201991)
    (di : reg (stage r k) 7 = Roles.procAddr slot) (live : LiveTables (r.state k).cpu.external) :
    Retained r (k+1) root (if canFs (r.state k).cpu.external slot = 0 then 0x201ac7 else 0x20199e) ∧
    Retained r k root 0x201998 := by
  have ha : (Roles.procAddr slot + 708).toNat = _ := procOffset slot 708 (by decide)
  have eq : (AddrMode.base 7 (.d32 708)).addr (stage r k) (0x201991 + num (3+4)) =
      Roles.procAddr slot + 708 := by
    change reg (stage r k) 7 + (708#32).signExtend 64 = _
    rw [di]; rfl
  obtain ⟨t, f⟩ := cmpMem32LowStep o h (.base 7 (.d32 708)) (by decide) rfl rfl 0 b201991
    eq (live.backed (by omega) (by omega))
  have z : cc (stage r (k+1)) 4 = decide (canFs (r.state k).cpu.external slot = 0) := by
    rw [cc, f, condHolds_4, cmpSpec_ZF]
    exact beq_zero_eq_decide _
  have b := cond32 o t.dest 4 0x129 _ z b201998 (by decide)
  simp only [decide_eq_true_eq] at b
  exact ⟨b, t⟩

theorem sameAuthority_stack (fl : Flow r k l (StackPart sp)) :
    SameAuthority (r.state k).cpu.external (r.state l).cpu.external :=
  sameAuthority_of_flow fl (by intro s x hx hs; unfold ProcRange at hx; have := hs.1; omega)

theorem sys_execve_eacces (o : Ordinary r) (h : Reached r k root 0x201980)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (room : Space (r.state k).cpu.external sp 15) (low : ret.toNat < 2^32)
    (di : reg (stage r k) 7 = Roles.procAddr slot) (live : LiveTables (r.state k).cpu.external)
    (deny : canFs (r.state k).cpu.external slot = 0) :
    SyscallResult r k (k+20) root ret sp 0xfffffffffffffff3 (StackPart sp) := by
  obtain ⟨d, fl, pos, _, keep, _, _, saved⟩ := execEnter (depth := 0) o h ptr top room
  obtain ⟨b,t⟩ := sys_execve_gate o d ((keep 7 (by decide) (by decide)).trans di) (live.flow fl)
  rw [ite_eq_left (((sameAuthority_stack fl slot).2.1).trans deny)] at b
  have u := Trap.mov64Imm32Step o b.dest 0x49 0xc7 (by decide) rfl rfl 0xfffffff3 b201ac7
  have st := (t.still.trans b.still).trans u.still
  obtain ⟨done, rsp, ax, regs, tail⟩ := execLeave o u.dest
    ((u.other 4 (by decide)).trans ((b.regs 4).trans ((t.regs 4).trans pos)))
    (saved.above (.plain st.frame)) low
  exact ⟨done, rsp, ax.trans u.val, regs, fl.trans (.plain (st.trans tail))⟩

end Channel
end JobChannel.HTTPS.Agent.Low
