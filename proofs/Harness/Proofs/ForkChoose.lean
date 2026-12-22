import Harness.Proofs.SchedFirstOps
import Harness.Proofs.ForkScan
import Harness.Proofs.ForkExecOps
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple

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
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

theorem busyOrFree (m : Ram) (le : n ≤ 16) : BusyUntil m n ∨ ∃ s, FirstFree m s := by
  induction n with
  | zero => left; intro s hs lt; omega
  | succ n ih =>
    rcases ih (by omega) with busy|free
    · by_cases can : 3 ≤ n ∧ procState m ⟨n,le⟩ = 0
      · exact .inr ⟨⟨n,le⟩,can.1,busy,can.2⟩
      left; intro s hs lt
      by_cases e : s.val = n
      · have eq : s = ⟨n,le⟩ := Fin.ext e
        rw [eq]; exact fun hz => can ⟨by omega,hz⟩
      exact busy s hs (by omega)
    · exact .inr free

theorem slotBranch (o : Ordinary r) (h : Reached r k root 0x20144b) :
    Reached r (k+2) root (if lo (stage r k) 14 = 0xffffffff then 0x2015cb else 0x201455) ∧
    Still r k (k+2) ∧ (∀ j, reg (stage r (k+2)) j = reg (stage r k) j) := by
  letI := binding r k; letI : MemoryLayout Uart.Bus := layout; letI := fetch root; letI := data root
  obtain ⟨t,edge,e⟩ := plain h 0x20144f
    (cmp_r32_imm8_rex_effect_step 0x20144b 0x41 0xfe 0xff (by decide) rfl rfl)
    (cmp_r32_imm8_rex_effect_exact 0x20144b 0x41 0xfe 0xff (by decide) rfl rfl)
    h.pc b20144b rfl rfl
  have v := Fetched.keep edge o (fun j => e.agrees.agree (.reg j) (by simp) rfl)
  have z : cc (stage r (k+1)) 4 = decide (lo (stage r k) 14 = 0xffffffff) := by
    rw [(Fetched.result edge o).next o]
    exact Sched.cmpBit (x := lo (stage r k) 14) (y := 0xffffffff) e.flags
  have br := cond32 o v.dest 4 0x176 _ z b20144f (by decide)
  have d := br.dest; simp only [decide_eq_true_eq] at d
  exact ⟨d,v.still.trans br.still,fun j => (br.regs j).trans (v.regs j)⟩

theorem chooseSlot (o : Ordinary r) (h : Reached r k root 0x20141f)
    (di : reg (stage r k) 7 = Roles.procAddr src) (ptr : reg (stage r k) 4 = sp)
    (live : LiveTables (M r k)) :
    ∃ l, Flow r k l (StackPart sp) ∧ reg (stage r l) 4 = sp ∧
      reg (stage r l) 13 = reg (stage r k) 13 ∧ reg (stage r l) 3 = Roles.procAddr src ∧
      ((BusyUntil (M r k) 16 ∧ Reached r l root 0x2015cb ∧ reg (stage r l) 0 = reg (stage r k) 0) ∨
       ∃ s, FirstFree (M r k) s ∧ Reached r l root 0x201455 ∧ reg (stage r l) 14 = num s.val) := by
  obtain ⟨d,st,x,y,bx,g⟩ := firstSlotHarness o h di
  have fl : Flow r k (k+4) (StackPart sp) := .plain st
  have r4 := (g 4 (by decide) (by decide) (by decide)).trans ptr
  have r13 := g 13 (by decide) (by decide) (by decide)
  have busy (n : Nat) (hb : BusyUntil (M r k) n) : BusyUntil (M r (k+4)) n := by
    intro s lo hi; rw [stateStack fl]; exact hb s lo hi
  rcases busyOrFree (M r k) (Nat.le_refl 16) with all|⟨s,free⟩
  · obtain ⟨d1,_,_,st1,g1⟩ := forkScan o d x y (live.flow fl) (Nat.le_refl 13) (busy 16 all)
    rw [ite_eq_right (by decide)] at d1
    have z := setSlot o d1 0xffffffff b201445
    obtain ⟨d2,st2,g2⟩ := slotBranch o z.dest
    rw [ite_eq_left (by rw [lo,z.val]; decide)] at d2
    have eq (j) (n14 : j ≠ 14) (n1 : j ≠ 1) := (g2 j).trans ((z.other j n14).trans (g1 j n14 n1))
    refine ⟨_,fl.trans (.plain (st1.trans (z.still.trans st2))),(eq 4 (by decide) (by decide)).trans r4,
      (eq 13 (by decide) (by decide)).trans r13,(eq 3 (by decide) (by decide)).trans bx,.inl ⟨all,d2,?_⟩⟩
    rw [eq 0 (by decide) (by decide),g 0 (by decide) (by decide) (by decide)]
  · have := free.1
    have sum : 3+(s.val-3) = s.val := by omega
    obtain ⟨d1,x1,y1,st1,g1⟩ := forkScan o d x y (live.flow fl) (n := s.val-3)
      (by omega) (by rw [sum]; exact busy _ free.2.1)
    rw [sum,ite_eq_left s.isLt] at d1
    rw [sum] at x1 y1
    have mid := fl.trans (.plain st1)
    obtain ⟨d2,st2,g2⟩ := checkSlot (slot := s) o d1 y1 (live.flow mid)
    rw [ite_eq_left (by rw [stateStack mid]; exact free.2.2)] at d2
    obtain ⟨d3,st3,g3⟩ := slotBranch o d2
    rw [ite_eq_right (by rw [lo,g2,x1]; exact (by decide : ∀ a : Fin 16, (num a.val).setWidth 32 ≠ 0xffffffff) s)] at d3
    have eq (j) (n14 : j ≠ 14) (n1 : j ≠ 1) := (g3 j).trans ((g2 j).trans (g1 j n14 n1))
    refine ⟨_,mid.trans (.plain (st2.trans st3)),(eq 4 (by decide) (by decide)).trans r4,
      (eq 13 (by decide) (by decide)).trans r13,(eq 3 (by decide) (by decide)).trans bx,
      .inr ⟨s,free,d3,(g3 14).trans ((g2 14).trans x1)⟩⟩

end Channel
end JobChannel.HTTPS.Agent.Low
