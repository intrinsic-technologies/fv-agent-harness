import Kernel.Proofs.SlotModelTrapPlan

namespace Kernel.Proofs.Direct.SlotModel.Trap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
variable {b c : PlatformState} {o : StepObs}

theorem Caches.stack (cache : Caches b c)
    (h : b.cpu.SS = DescriptorRead.kss ∨ ∃ old, b.cpu.SS = nullDataSegment old) :
    c.cpu.SS = b.cpu.SS := by
  rcases h with ss | ⟨old,ss⟩
  · exact (cache.ss ss).trans ss.symm
  exact (cache.null old ss).trans ss.symm

theorem Caches.nonCode (cache : Caches b c)
    (h : b.cpu.SS = DescriptorRead.kss ∨ ∃ old, b.cpu.SS = nullDataSegment old)
    (code : b.cpu.SS.is_code = some false) : c.cpu.SS.is_code = some false := by
  rw [cache.stack h,code]

theorem Caches.flatStack (cache : Caches b c)
    (h : b.cpu.SS = DescriptorRead.kss ∨ ∃ old, b.cpu.SS = nullDataSegment old)
    (flat : b.cpu.SS.is_64bit_mode_data_segment = some false) :
    c.cpu.SS.is_64bit_mode_data_segment = some false := by
  rw [cache.stack h,flat]

variable [Kernel.Proofs.NetworkConfig]

theorem Checked.stack (h : Checked w e sig i b c o) :
    c.cpu.SS = b.cpu.SS ∨ c.cpu.SS = DescriptorRead.kss ∨
      c.cpu.SS = RunNmi.nullStack b.cpu.SS := by
  rcases h with p | ⟨_,ret⟩
  · cases p with
    | enter p =>
      have eq : (raiseSignal (sig i) b).cpu.SS = b.cpu.SS := by
        rcases sig i with _ | (_ | _) <;> rfl
      have priv := (p.before.raise (sig i)).core.priv
      left
      refine (show c.cpu.SS = RunNmi.tempSS (input e (raiseSignal (sig i) b)).CPL
        (raiseSignal (sig i) b).cpu.SS from congrArg (·.SS) p.enter.cpu).trans ?_
      rw [priv,eq]
      rfl
    | @leave z k a d t obs r p =>
      have eq : (raiseSignal (sig (k+1)) b).cpu.SS = b.cpu.SS := by
        rcases sig (k+1) with _ | (_ | _) <;> rfl
      right
      rw [p.leave.cpu]
      cases z
      · exact .inl rfl
      · exact .inr (congrArg RunNmi.nullStack eq)
  exact .inl ret.cacheEq.2

theorem Checked.roles (h : Checked w e sig i b c o)
    (code : b.cpu.SS.is_code = some false)
    (flat : b.cpu.SS.is_64bit_mode_data_segment = some false) :
    c.cpu.SS.is_code = some false ∧ c.cpu.SS.is_64bit_mode_data_segment = some false := by
  rcases h.stack with eq | eq | eq <;> rw [eq]
  · exact ⟨code,flat⟩
  · exact ⟨rfl,rfl⟩
  · exact ⟨code,flat⟩

theorem Checked.stackRoles (path : Span e sig (Checked w e sig) i b j c)
    (code : b.cpu.SS.is_code = some false)
    (flat : b.cpu.SS.is_64bit_mode_data_segment = some false) :
    c.cpu.SS.is_code = some false ∧ c.cpu.SS.is_64bit_mode_data_segment = some false :=
  path.fold (fun _ a => a.cpu.SS.is_code = some false ∧
    a.cpu.SS.is_64bit_mode_data_segment = some false) ⟨code,flat⟩
      (fun _ _ _ _ h _ edge => edge.roles h.1 h.2)

end Kernel.Proofs.Direct.SlotModel.Trap
