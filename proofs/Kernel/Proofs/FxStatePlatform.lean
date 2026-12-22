import Kernel.Proofs.FxStatePlan
import Kernel.Proofs.LeafOne
import Kernel.Proofs.Boundary

namespace Kernel.Proofs.Direct.FxState.Save
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.Statement
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 240000
set_option backward.isDefEq.lazyWhnfCore false

theorem canonical {e : PlatformEnv} (h : EnvValid c6iMetalLayout e) (b : PlatformState) :
    Canonical (bindAt e b) Uart.Bus :=
  h.1.2.2.2.2.2.2.2.1

theorem fxsr {inst : Bindings} (h : Walk.PlatformControls inst) (s : BusCpu) :
    Prelude.ReportsCPUFeature inst.processor s CPUID_FXSR_Encoding true := by
  obtain ⟨e,he,hp,_⟩ := h
  rw [hp]
  let t : RamState := {s with external := {}}
  obtain ⟨v,hv⟩ := answers_feature (env_answers he t) CPUID_FXSR_Encoding
  have read : (@CPUID_FXSR Ram e.staticBindings.processor.cpuidBinding).run t = (.ok v,t) :=
    specM_liftNoSourceException_run _ _ _ _ hv
  have enabled := he.1.2.2.2.2.1.1 t
  rw [read] at enabled
  have eq : v = true := Except.ok.inj enabled
  subst v
  obtain ⟨⟨_,_,_,_⟩,top⟩ := env_answers he t 0 0
  obtain ⟨⟨_,_,_,_⟩,leaf⟩ := env_answers he t 1 0
  have bit := (leaf_bit (leaf_one top) leaf CPUID_FXSR_Encoding rfl rfl
    (congrArg Prod.fst hv)).2
  have aval := (memory_features he s).1
  have regs := cpuid_copy (s := t) (t := s) rfl rfl leaf
  apply reportsCPUFeature_of_run (s' := s)
  unfold Read_CPUID_Feature
  rw [show CPUID_FXSR_Encoding.leaf = 1 by rfl,
      show CPUID_FXSR_Encoding.subleaf = 0 by rfl,specM_bind_run _ _ aval]
  simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
  rw [specM_bind_run _ _ regs]
  dsimp only
  rw [bit]
  rfl

end Kernel.Proofs.Direct.FxState.Save
