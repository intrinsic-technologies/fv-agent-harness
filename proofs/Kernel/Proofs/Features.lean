import Kernel.Spec.Statement
import X86Proofs.Core.ReadOnly

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {σ τ : Type} {e : PlatformEnv} {l : LayoutConfig}

abbrev Answers (p : Processor) (s : X86.State σ) :=
  ∀ leaf sub, ∃ v, (@Get_CPUID_Value σ p.cpuidBinding leaf sub).run s = (.ok v,s)

theorem cpuid_equiv (p : Processor) (s : X86.State σ) (t : X86.State τ)
    (hx : s.XCR0 = t.XCR0) (hc : s.CR4 = t.CR4) (a b : BitVec 32) :
    cpuidResult p s a b = cpuidResult p t a b := by
  unfold cpuidResult
  rw [hx,hc]

theorem env_answers (he : EnvValid l e) (s : X86.State σ) :
    Answers e.staticBindings.processor s := by
  let t : X86.State Ram := {s with external := {}}
  intro a b
  obtain ⟨v,hv⟩ := he.1.2.2.2.1 a b t
  refine ⟨v,?_⟩
  change (@Get_CPUID_Value Ram e.staticBindings.processor.cpuidBinding a b).run t = _ at hv
  rw [getCPUIDValue_eq] at hv ⊢
  change (cpuidResult _ t a b,t) = _ at hv
  change (cpuidResult _ s a b,s) = _
  rw [cpuid_equiv _ s t rfl rfl, (Prod.mk.inj hv).1]

theorem answers_leaf {p : Processor} {s : X86.State σ}
    (h : Answers p s) (leaf sub : BitVec 32) :
    ∃ b, (@CPUID_Leaf_Available σ p.cpuidBinding leaf sub).run s = (.ok b,s) := by
  letI : Get_CPUID_Value.Binding σ := p.cpuidBinding
  obtain ⟨⟨ma,mb,mc,md⟩,hm⟩ := h
    (if BitVec.extractLsb' 31 1 leaf == 0 then 0 else 0x80000000) 0
  obtain ⟨⟨a,b,c,d⟩,hl⟩ := h leaf 0
  obtain ⟨⟨a',b',c',d'⟩,h7⟩ := h 7 0
  obtain ⟨⟨a1,b1,c1,d1⟩,h1⟩ := h 1 0
  obtain ⟨⟨a2,b2,c2,d2⟩,h71⟩ := h 7 1
  unfold CPUID_Leaf_Available
  rw (config := {transparency := .default}) [specM_bind_run _ _ hm]
  dsimp only
  split
  · exact ⟨_,rfl⟩
  · split
    · rw [specM_bind_run _ _ hl]
      exact ⟨_,rfl⟩
    · split
      · rw [specM_bind_run _ _ h1]
        exact ⟨_,rfl⟩
      · split
        · rw [specM_bind_run _ _ h7]
          dsimp only
          split
          · exact ⟨_,rfl⟩
          · rw [specM_bind_run _ _ hl]
            exact ⟨_,rfl⟩
        · split
          · rw [specM_bind_run _ _ h7]
            dsimp only
            split
            · exact ⟨_,rfl⟩
            · rw [specM_bind_run _ _ hl]
              exact ⟨_,rfl⟩
          · split
            · rw [specM_bind_run _ _ h7]
              dsimp only
              split
              · exact ⟨_,rfl⟩
              · rw [specM_bind_run _ _ h71]
                dsimp only
                split
                · exact ⟨_,rfl⟩
                · rw [specM_bind_run _ _ hl]
                  exact ⟨_,rfl⟩
            · exact ⟨_,rfl⟩

theorem answers_feature {p : Processor} {s : X86.State σ}
    (h : Answers p s) (feature : CPUID_Feature) :
    ∃ b, (@Read_CPUID_Feature σ p.cpuidBinding feature).run s = (.ok b,s) := by
  obtain ⟨u,hu⟩ := answers_leaf h feature.leaf feature.subleaf
  obtain ⟨⟨a,b,c,d⟩,hr⟩ := h feature.leaf feature.subleaf
  obtain ⟨v,hv⟩ := decodeCPUIDFeature_run feature a b c d
  refine ⟨u && v,?_⟩
  unfold Read_CPUID_Feature
  rw [specM_bind_run _ _ hu]
  cases u
  · rfl
  · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,Bool.true_and]
    rw [specM_bind_run _ _ hr]
    dsimp only
    rw [hv]
    rfl

theorem total_feature (he : EnvValid l e) (s : X86.State σ) (feature : CPUID_Feature) :
    ∃ b, Prelude.ReportsCPUFeature e.staticBindings.processor s feature b := by
  obtain ⟨b,hb⟩ := answers_feature (env_answers he s) feature
  exact ⟨b,reportsCPUFeature_of_run hb⟩

end Kernel.Proofs.Direct
