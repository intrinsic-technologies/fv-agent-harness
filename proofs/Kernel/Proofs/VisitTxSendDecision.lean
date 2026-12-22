import Kernel.Proofs.VisitTxSendIssue
import Kernel.Proofs.VisitTxSendTests

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Direct.SlotModel.EgressRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b root a : PlatformState} {i lo : Nat} {x y : View} {s : Addr}

def Tally (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b root : PlatformState) (x : View) (s : Addr) (lo : Nat) : Resume.Post :=
  fun j c => ∃ z, EgressRun.Returned x s z ∧ Cursor w e sig b root z j c ∧
    (z.regs[0] ≠ 0 → Paid (traceWith e sig b) lo j x.regs[3].toNat)

theorem Cursor.tally (p : Cursor w e sig b root y i a) (handler : KernelHandler w e sig)
    (sp : x.regs[4] = s + 8 + 8) (stack : Stack s) (low : lo ≤ i)
    (h : Tested (EgressRun.entry x s) y) (ok : denied (EgressRun.entry x s) = false) :
    Resume.PlanCost e sig (Tick w e sig) 7 i a (Tally w e sig b root x s lo) := by
  have ip : y.pc = 0x207815 := by simpa [ok] using h.pc
  refine (p.block handler (Budget.inc_frame ip)).bind (m := 6) ?_
  rintro j₁ c₁ ⟨le₁,_,rfl,p₁⟩
  refine (p₁.mark handler (storeFrame rfl) (Charge.first h ok)).bind (m := 5) ?_
  rintro j₂ c₂ ⟨p₂,f,le₂,eq₂,first⟩
  refine (p₂.block handler (Budget.add_bytes rfl)).bind (m := 4) ?_
  rintro j₃ c₃ ⟨le₃,_,rfl,p₃⟩
  refine (p₃.mark handler (storeBytes rfl) (Charge.second h ok)).bind (m := 3) ?_
  rintro j₄ c₄ ⟨p₄,u,le₄,eq₄,second⟩
  refine (p₄.block handler (Budget.success rfl)).bind (m := 2) ?_
  rintro j₅ c₅ ⟨le₅,_,rfl,p₅⟩
  apply (p₅.block handler (Budget.leave sp stack (updated_exit h ok))).weaken
  rintro j c ⟨le,z,hz,pz⟩
  refine ⟨z,hz,pz,fun _ => ?_⟩
  have mem : Frame Inputs (charged (EgressRun.entry x s)) (traceWith e sig b j).cpu.external := by
    rw [pz.point.actual]
    have keep := pz.point.mt.mem
    rw [hz.ram,output,ok] at keep
    exact keep
  have paid := Paid.ofIssues (lo := lo) h ok first second (by omega) (by omega)
    (hi := j) (by omega) mem
  have len : (EgressRun.entry x s).regs[7] = x.regs[3] := by simp [EgressRun.entry,View.put]
  rw [len] at paid
  exact paid

theorem Cursor.finish (p : Cursor w e sig b root y i a) (handler : KernelHandler w e sig)
    (sp : x.regs[4] = s + 8 + 8) (stack : Stack s) (low : lo ≤ i)
    (h : Tested (EgressRun.entry x s) y) :
    Resume.PlanCost e sig (Tick w e sig) (changes (EgressRun.entry x s) + 2) i a
      (Tally w e sig b root x s lo) := by
  unfold changes
  cases ok : denied (EgressRun.entry x s)
  · exact p.tally handler sp stack low h ok
  · have hu : Updated (EgressRun.entry x s) y :=
      ⟨by simpa [ok] using h.pc,by simpa [ok] using h.ax,h.regs,by simpa [ok] using h.ram⟩
    apply (p.block handler (Budget.leave sp stack hu)).weaken
    rintro j c ⟨_,z,hz,pz⟩
    exact ⟨z,hz,pz,fun nz => False.elim (nz (by simpa [ok] using hz.ax))⟩

theorem Cursor.charge (p : Cursor w e sig b root x i a) (handler : KernelHandler w e sig)
    (ip : x.pc = 0x20952c) (sp : x.regs[4] = s + 8 + 8) (stack : Stack s) (low : lo ≤ i) :
    Resume.PlanCost e sig (Tick w e sig) (EgressRun.cost x s) i a (Tally w e sig b root x s lo) := by
  unfold EgressRun.cost
  refine (p.block handler (Budget.enter ip sp stack)).bind ?_
  rintro j c ⟨le,_,rfl,p₁⟩
  rw [Nat.add_assoc (6 + checks (EgressRun.entry x s))]
  refine (p₁.block handler (Budget.budget_check rfl)).bind ?_
  rintro k d ⟨le',y,h,p₂⟩
  exact p₂.finish handler sp stack (by omega) h

theorem Cursor.decision (p : Cursor w e sig b root x i a) (handler : KernelHandler w e sig)
    (ip : x.pc = 0x209523) (sp : x.regs[4] = s + 8 + 8) (stack : Stack s) :
    Resume.PlanCost e sig (Tick w e sig) (decisionCost x s) i a
      (fun j c => Decision w e sig b root x s i j c ∧
        Ready w e c ∧ KernelState c ∧ Kept root c ∧ DataKept root c) := by
  unfold decisionCost
  refine (p.block handler (Budget.verdict ip)).bind ?_
  rintro j c ⟨le,y,⟨pc,regs,ram⟩,py⟩
  by_cases h : x.regs[0] = 0
  · rw [ite_eq_left h] at pc ⊢
    apply Resume.PlanCost.here
    unfold Decision
    rw [ite_eq_left h]
    exact ⟨⟨y,pc,regs,ram,py.point⟩,py.point.ready,py.kernel,py.point.kept,py.data⟩
  · rw [ite_eq_right h] at pc ⊢
    have sp' : y.regs[4] = s+8+8 := by rw [regs,sp]
    obtain ⟨costEq,returned⟩ := same_call s regs ram
    apply ((py.charge handler pc sp' stack (lo := i) (by omega)).recount costEq).weaken
    rintro k d ⟨z,hz,pz,paid⟩
    unfold Decision
    rw [ite_eq_right h]
    rw [regs] at paid
    exact ⟨⟨z,returned z hz,pz.point,paid⟩,pz.point.ready,pz.kernel,pz.point.kept,pz.data⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Budget
