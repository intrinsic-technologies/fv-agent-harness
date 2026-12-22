import Kernel.Proofs.EgressRunPaid
import Kernel.Proofs.EgressRunCall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.EgressRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ root b : PlatformState} {i lo : Nat} {x y : View} {s : Addr}

def Result (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b₀ root : PlatformState)
    (x : View) (s : Addr) (lo : Nat) : Resume.Post :=
  fun j c => ∃ z, Returned x s z ∧ Point w e sig b₀ root z j c ∧
    (z.regs[0] ≠ 0 → Paid (traceWith e sig b₀) lo j x.regs[3].toNat)

theorem Point.tally (p : Point w e sig b₀ root y i b) (handler : Handler w e sig)
    (sp : x.regs[4] = s + 8 + 8) (stack : Stack s) (low : lo ≤ i)
    (h : Tested (entry x s) y) (ok : denied (entry x s) = false) :
    Resume.PlanCost e sig (Checked w e sig) 7 i b (Result w e sig b₀ root x s lo) := by
  have ip : y.pc = 0x207815 := by simpa [ok] using h.pc
  refine (p.mark handler (inc_frame ip)).bind (m := 6) ?_
  rintro j₁ c₁ ⟨p₁,k₁,le₁,eq₁,_⟩
  refine (p₁.mark handler (store_frame rfl)).bind (m := 5) ?_
  rintro j₂ c₂ ⟨p₂,f,le₂,eq₂,first⟩
  refine (p₂.mark handler (add_bytes rfl)).bind (m := 4) ?_
  rintro j₃ c₃ ⟨p₃,k₃,le₃,eq₃,_⟩
  refine (p₃.mark handler (store_bytes rfl)).bind (m := 3) ?_
  rintro j₄ c₄ ⟨p₄,u,le₄,eq₄,second⟩
  refine (p₄.mark handler (success rfl)).bind (m := 2) ?_
  rintro j₅ c₅ ⟨p₅,k₅,le₅,eq₅,_⟩
  apply (p₅.block handler (leave sp stack (updated_exit h ok))).weaken
  rintro j c ⟨le,z,hz,pz⟩
  refine ⟨z,hz,pz,fun _ => ?_⟩
  have finalMem : Frame Inputs (charged (entry x s)) (traceWith e sig b₀ j).cpu.external := by
    rw [pz.actual]
    have mem := pz.mt.mem
    rw [hz.ram,output,ok] at mem
    exact mem
  have paid := Paid.ofIssues (lo := lo) h ok first second (by omega) (by omega)
    (hi := j) (by omega) finalMem
  have len : (entry x s).regs[7] = x.regs[3] := by simp [entry,View.put]
  rw [len] at paid
  exact paid

theorem Point.finish (p : Point w e sig b₀ root y i b) (handler : Handler w e sig)
    (sp : x.regs[4] = s + 8 + 8) (stack : Stack s) (low : lo ≤ i)
    (h : Tested (entry x s) y) :
    Resume.PlanCost e sig (Checked w e sig) (changes (entry x s) + 2) i b
      (Result w e sig b₀ root x s lo) := by
  unfold changes
  cases ok : denied (entry x s)
  · exact p.tally handler sp stack low h ok
  · have hu : Updated (entry x s) y :=
      ⟨by simpa [ok] using h.pc,by simpa [ok] using h.ax,h.regs,by simpa [ok] using h.ram⟩
    apply (p.block handler (leave sp stack hu)).weaken
    rintro j c ⟨_,z,hz,pz⟩
    exact ⟨z,hz,pz,fun nz => False.elim (nz (by simpa [ok] using hz.ax))⟩

end Kernel.Proofs.Direct.SlotModel.EgressRun
