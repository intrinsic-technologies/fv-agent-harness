import Kernel.Proofs.Features

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {σ τ : Type} {e : PlatformEnv} {l : LayoutConfig} {p : Processor}
variable {s : X86.State σ} {t : X86.State τ}

theorem cpuid_copy (hx : s.XCR0 = t.XCR0) (hc : s.CR4 = t.CR4)
    {a b : BitVec 32} {r : Cpuid.Registers}
    (h : (@Get_CPUID_Value σ p.cpuidBinding a b).run s = (.ok r,s)) :
    (@Get_CPUID_Value τ p.cpuidBinding a b).run t = (.ok r,t) := by
  rw [getCPUIDValue_eq] at h ⊢
  change (cpuidResult p s a b,s) = _ at h
  change (cpuidResult p t a b,t) = _
  rw [← cpuid_equiv _ s t hx hc, (Prod.mk.inj h).1]

theorem leaf_one {a b c d : BitVec 32}
    (h : (@Get_CPUID_Value σ p.cpuidBinding 0 0).run s = (.ok (a,b,c,d),s)) :
    (@CPUID_Leaf_Available σ p.cpuidBinding 1 0).run s =
      (.ok (!decide ((1 : Int) > (a.toNat : Int))),s) := by
  unfold CPUID_Leaf_Available
  rw (config := {transparency := .default}) [specM_bind_run _ _ h]
  dsimp only
  change ExceptT.run (if decide ((1 : Int) > (a.toNat : Int)) = true then _ else _ : Runtime.SpecM Empty (X86.State σ) Bool) s = _
  cases decide ((1 : Int) > (a.toNat : Int)) <;> rfl

theorem leaf_bit {a b c d : BitVec 32} {u : Bool}
    (hl : (@CPUID_Leaf_Available σ p.cpuidBinding 1 0).run s = (.ok u,s))
    (hr : (@Get_CPUID_Value σ p.cpuidBinding 1 0).run s = (.ok (a,b,c,d),s))
    (f : CPUID_Feature) (hf : f.leaf = 1) (hg : f.subleaf = 0)
    (h : ((@Read_CPUID_Feature σ p.cpuidBinding f).run s).1 = .ok true) :
    u = true ∧ Decode_CPUID_Feature f a b c d = .ok true := by
  unfold Read_CPUID_Feature at h
  rw [hf,hg,specM_bind_run _ _ hl] at h
  cases u
  · change (Except.ok false : Except (Runtime.Error Empty) Bool) = .ok true at h
    cases Except.ok.inj h
  · refine ⟨rfl,?_⟩
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    rw [specM_bind_run _ _ hr] at h
    dsimp only at h
    obtain ⟨v, hv⟩ := decodeCPUIDFeature_run f a b c d
    rw [hv] at h
    change Except.ok v = _ at h
    rw [hv,Except.ok.inj h]

theorem memory_features (he : EnvValid l e) (s : X86.State σ) :
    letI := e.staticBindings.processor.cpuidBinding (σ := σ)
    (CPUID_Leaf_Available 1 0).run s = (.ok true,s) ∧
    ∃ a b c d, (Get_CPUID_Value 1 0).run s = (.ok (a,b,c,d),s) ∧
      Decode_CPUID_Feature CPUID_MTRR_Encoding a b c d = .ok true ∧
      Decode_CPUID_Feature CPUID_PAT_Encoding a b c d = .ok true := by
  let t : X86.State Ram := {s with external := {}}
  obtain ⟨⟨m,mb,mc,md⟩,hm⟩ := env_answers he t 0 0
  obtain ⟨⟨a,b,c,d⟩,hr⟩ := env_answers he t 1 0
  have h := he.1.2.2.2.2.1.2.2.2.2.2
  have ⟨hu,hmt⟩ := leaf_bit (leaf_one hm) hr CPUID_MTRR_Encoding rfl rfl (h.1 t)
  have ⟨_,hpat⟩ := leaf_bit (leaf_one hm) hr CPUID_PAT_Encoding rfl rfl (h.2.1 t)
  refine ⟨?_,a,b,c,d,cpuid_copy (s := t) (t := s) rfl rfl hr,hmt,hpat⟩
  rw [leaf_one (cpuid_copy (s := t) (t := s) rfl rfl hm),hu]

end Kernel.Proofs.Direct
