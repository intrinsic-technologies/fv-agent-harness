import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Nop.Triple
import Harness.Proofs.ForkInstructions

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
variable {root ret sp p : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes Dispatch
variable {parent child : Fin 16} {n depth : Nat}

def procState (m : Ram) (s : Fin 16) := memLoad m (stateAddr s) 32

def BusyUntil (m : Ram) (stop : Nat) : Prop :=
  ∀ s : Fin 16, 3 ≤ s.val → s.val < stop → procState m s ≠ 0

def FirstFree (m : Ram) (s : Fin 16) : Prop :=
  3 ≤ s.val ∧ BusyUntil m s.val ∧ procState m s = 0

def scanDelta (n : Nat) : Word := num (n * 912) - num (16 * 912)

private theorem ptrEq (s : Fin 16) : scanDelta s.val + 0x210dc0 = stateAddr s := by
  revert s; decide

theorem stateStack (fl : Flow r k l (StackPart sp)) (s : Fin 16) :
    procState (r.state l).cpu.external s = procState (r.state k).cpu.external s := by
  have := stateAddr_val s
  apply flowMemLoadEq fl _ _ (by omega)
  intro j hj hs
  have := small_add (a := stateAddr s) (i := j) (by omega)
  have := hs.1; omega

theorem setSlot (o : Ordinary r) (h : Reached r k root p) (v : BitVec 32)
    (part : Slice p (0x41 :: 0xbe :: immBytes 32 v)) :
    Changed r k root (p+6) 14 (v.setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h (p+6)
    (mov_r32_imm32_rex_effect_step p 0x41 0xbe (by decide) (by unfold MovImmOpcode; decide) v)
    (mov_r32_imm32_rex_effect_exact p 0x41 0xbe (by decide) (by unfold MovImmOpcode; decide) v)
    h.pc part rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.rip]; simp; exact ne) rfl

private theorem alignScan (o : Ordinary r) (h : Reached r k root 0x20142f) :
    Retained r k root 0x201430 := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x201430 (nop_effect_step 0x20142f)
    (nop_effect_exact 0x20142f) h.pc b20142f rfl rfl
  exact Fetched.keep step o fun z => e.agrees.agree (.reg z) (by simp) rfl

theorem firstSlotHarness (o : Ordinary r) (h : Reached r k root 0x20141f)
    (di : reg (stage r k) 7 = Roles.procAddr parent) :
    Reached r (k+4) root 0x201430 ∧ Still r k (k+4) ∧
    reg (stage r (k+4)) 14 = num 3 ∧ reg (stage r (k+4)) 1 = scanDelta 3 ∧
    reg (stage r (k+4)) 3 = Roles.procAddr parent ∧
    (∀ j, j ≠ 14 → j ≠ 1 → j ≠ 3 → reg (stage r (k+4)) j = reg (stage r k) j) := by
  have a : Changed r k root 0x201422 3 (Roles.procAddr parent) := by
    rw [←di]
    exact mov64RRStep o h 0x48 0xfb (by decide) rfl b20141f
  have b : Changed r (k+1) root 0x201428 14 (num 3) := setSlot o a.dest 3 b201422
  have c : Changed r (k+2) root 0x20142f 1 (scanDelta 3) :=
    Trap.mov64Imm32Step o b.dest 0x48 0xc1 (by decide) rfl rfl 0xffffd1b0 b201428
  have d := alignScan o c.dest
  refine ⟨d.dest,(a.still.trans b.still).trans (c.still.trans d.still),?_,?_,?_,?_⟩
  · rw [d.regs,c.other 14 (by decide),b.val]
  · rw [d.regs,c.val]
  · rw [d.regs,c.other 3 (by decide),b.other 3 (by decide),a.val]
  · intro j n14 n1 n3; rw [d.regs,c.other j n1,b.other j n14,a.other j n3]

theorem checkSlot (o : Ordinary r) (h : Reached r k root 0x201430)
    (cx : reg (stage r k) 1 = scanDelta slot.val) (live : LiveTables (r.state k).cpu.external) :
    Reached r (k+2) root (if procState (r.state k).cpu.external slot = 0 then 0x20144b else 0x201439) ∧
    Still r k (k+2) ∧ (∀ j, reg (stage r (k+2)) j = reg (stage r k) j) := by
  have hb := stateAddr_val slot
  obtain ⟨t,f⟩ := cmpMem32LowStep o h (.base 1 (.d32 0x210dc0)) (by decide) rfl rfl 0 b201430
    (a := stateAddr slot) (by change reg (stage r k) 1 + 0x210dc0 = _; rw [cx,ptrEq])
    (live.backed (by omega) (by omega))
  have z : cc (stage r (k+1)) 4 = decide (procState (r.state k).cpu.external slot = 0) := by
    rw [cc,f,condHolds_4,cmpSpec_ZF]; exact beq_zero_eq_decide _
  have b := cond8 o t.dest 4 0x12 _ z b201437 (by decide)
  have d := b.dest; simp only [decide_eq_true_eq] at d
  exact ⟨d,t.still.trans b.still,fun j => (b.regs j).trans (t.regs j)⟩

private theorem nextSlot (o : Ordinary r) (h : Reached r k root 0x201439) :
    Changed r k root 0x20143c 14 (((reg (stage r k) 14).setWidth 32 + 1).setWidth 64) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x20143c
    (inc_r32_rex_effect_step 0x201439 0x41 0xc6 (by decide) rfl rfl)
    (inc_r32_rex_effect_exact 0x201439 0x41 0xc6 (by decide) rfl rfl)
    h.pc b201439 rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 14,.flags,.rip]; simp; exact ne) rfl

private theorem skipSlot (o : Ordinary r) (h : Reached r k root 0x201430)
    (ix : reg (stage r k) 14 = num slot.val) (cx : reg (stage r k) 1 = scanDelta slot.val)
    (live : LiveTables (r.state k).cpu.external) (busy : procState (r.state k).cpu.external slot ≠ 0) :
    Reached r (k+5) root (if slot.val+1 < 16 then 0x201430 else 0x201445) ∧
    reg (stage r (k+5)) 14 = num (slot.val+1) ∧ reg (stage r (k+5)) 1 = scanDelta (slot.val+1) ∧
    Still r k (k+5) ∧ (∀ j, j ≠ 14 → j ≠ 1 → reg (stage r (k+5)) j = reg (stage r k) j) := by
  obtain ⟨d,st,regs⟩ := checkSlot (slot := slot) o h cx live
  rw [ite_eq_right busy] at d
  have t := nextSlot o d
  obtain ⟨u,f⟩ := advanceSlot o t.dest
  have z : cc (stage r (k+4)) 5 = decide (slot.val+1 < 16) := by
    rw [cc,f,t.other 1 (by decide),regs,cx]
    exact (by decide : ∀ s : Fin 16, condHolds 5 (addSpec (scanDelta s.val) (912 : Word)).2 =
      decide (s.val+1 < 16)) slot
  have b := cond8 o u.dest 5 0xeb _ z b201443 (by decide)
  have res := b.dest; simp only [decide_eq_true_eq] at res
  refine ⟨res,?_,?_,st.trans (t.still.trans (u.still.trans b.still)),?_⟩
  · rw [b.regs,u.other 14 (by decide),t.val,regs,ix]
    exact (by decide : ∀ s : Fin 16, ((num s.val).setWidth 32 + 1).setWidth 64 = num (s.val+1)) slot
  · rw [b.regs,u.val,t.other 1 (by decide),regs,cx]
    exact (by decide : ∀ j : Fin 16, scanDelta j.val + 912 = scanDelta (j.val+1)) slot
  · intro j n14 n1; rw [b.regs,u.other j n1,t.other j n14,regs]

theorem forkScan (o : Ordinary r) (h : Reached r k root 0x201430)
    (cx : reg (stage r k) 14 = num 3) (dx : reg (stage r k) 1 = scanDelta 3)
    (live : LiveTables (r.state k).cpu.external)
    (hn : n ≤ 13) (busy : BusyUntil (r.state k).cpu.external (3+n)) :
    Reached r (k+5*n) root (if 3+n < 16 then 0x201430 else 0x201445) ∧
    reg (stage r (k+5*n)) 14 = num (3+n) ∧ reg (stage r (k+5*n)) 1 = scanDelta (3+n) ∧
    Still r k (k+5*n) ∧ (∀ j, j ≠ 14 → j ≠ 1 → reg (stage r (k+5*n)) j = reg (stage r k) j) := by
  induction n with
  | zero => exact ⟨h,cx,dx,⟨Nat.le_refl _, by intros; omega, by intros; omega, .refl⟩, fun _ _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨d,x,y,st,keep⟩ := ih (by omega) (fun s lo hi => busy s lo (by omega))
    rw [ite_eq_left (by omega)] at d
    let s : Fin 16 := ⟨3+i,by omega⟩
    have taken : procState (r.state (k+5*i)).cpu.external s ≠ 0 := by
      rw [stateStack (sp := 0) (.plain st)]; exact busy s (by change 3 ≤ 3+i; omega) (by change 3+i < 3+(i+1); omega)
    obtain ⟨next,x',y',st',keep'⟩ := skipSlot (slot := s) o d x y (live.flow (P := fun _ => False) (.plain st)) taken
    rw [show k+5*(i+1) = k+5*i+5 by omega]
    exact ⟨next,x',y',st.trans st',fun j n1 n2 => (keep' j n1 n2).trans (keep j n1 n2)⟩

end Channel
end JobChannel.HTTPS.Agent.Low
