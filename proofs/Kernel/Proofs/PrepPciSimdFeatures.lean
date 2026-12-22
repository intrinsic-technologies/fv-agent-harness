import Kernel.Proofs.Translate
import Kernel.Proofs.LeafOne

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.Statement
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000
set_option backward.isDefEq.lazyWhnfCore false

private theorem simdBit {e : PlatformEnv} (he : EnvValid c6iMetalLayout e)
    (s : BusCpu) (f : CPUID_Feature) (base : f.leaf = 1) (sub : f.subleaf = 0)
    (enabled : ∀ t : X86.State Ram,
      ((Runtime.liftNoSourceException (exception := X86.Exception)
        (@Read_CPUID_Feature Ram e.staticBindings.processor.cpuidBinding f)).run t).1 = .ok true) :
    Prelude.ReportsCPUFeature e.staticBindings.processor s f true := by
  let t : X86.State Ram := {s with external := {}}
  obtain ⟨v,hv⟩ := answers_feature (env_answers he t) f
  have on := enabled t
  rw [specM_liftNoSourceException_run _ _ _ _ hv] at on
  have eq : v = true := Except.ok.inj on
  subst v
  obtain ⟨⟨_,_,_,_⟩,top⟩ := env_answers he t 0 0
  obtain ⟨⟨_,_,_,_⟩,leaf⟩ := env_answers he t 1 0
  have bit := (leaf_bit (leaf_one top) leaf f base sub (congrArg Prod.fst hv)).2
  have aval := (memory_features he s).1
  have regs := cpuid_copy (s := t) (t := s) rfl rfl leaf
  apply reportsCPUFeature_of_run (s' := s)
  unfold Read_CPUID_Feature
  rw [base,sub,specM_bind_run _ _ aval]
  simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
  rw [specM_bind_run _ _ regs]
  dsimp only
  rw [bit]
  rfl

theorem sse {inst : Bindings} (h : Walk.PlatformControls inst) (s : BusCpu) :
    Prelude.ReportsCPUFeature inst.processor s CPUID_SSE_Encoding true := by
  obtain ⟨e,he,hp,_⟩ := h
  rw [hp]
  exact simdBit he s _ rfl rfl he.1.2.2.2.2.1.2.2.1

theorem sse2 {inst : Bindings} (h : Walk.PlatformControls inst) (s : BusCpu) :
    Prelude.ReportsCPUFeature inst.processor s CPUID_SSE2_Encoding true := by
  obtain ⟨e,he,hp,_⟩ := h
  rw [hp]
  exact simdBit he s _ rfl rfl he.1.2.2.2.2.1.2.2.2.1

end Kernel.Proofs.Direct.UserInstr.Fx
