import Kernel.Proofs.FxStateUserInstrStack

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option pp.structureInstances false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option backward.isDefEq.lazyWhnfCore false

variable {α β : Type}

theorem Uniform.withValue {m : Action α} {v : α} {k : α → Action β}
    (run : ∀ s, Enabled s → m.run s = (.ok v,s))
    (body : Uniform (k v)) : Uniform (m >>= k) := by
  intro s h
  obtain ⟨r,t,p,hk⟩ := body s h
  exact ⟨r,t,p,fun z => (specM_bind_run _ _ (run (overlay s z)
    ⟨h.cr0,h.cr4,h.flat,h.lma⟩)).trans (hk z)⟩

theorem Uniform.in64 {k : Bool → Action α} (body : Uniform (k true)) :
    Uniform (In_64Bit_Mode >>= k) :=
  Uniform.withValue (fun _ h => h.mode) body

theorem Uniform.getThen (k : BusCpu → Action α)
    (same : ∀ s z, k (overlay s z) = k s) (body : ∀ s, Uniform (k s)) :
    Uniform (get >>= k) := Uniform.getBind k same (fun s h => body s s h)

theorem Uniform.linear {seg : Segment} {off lin : Addr} {k : Addr → Action α}
    (access : SegAccess seg off lin) (body : Uniform (k lin)) :
    Uniform (get >>= fun s => Compute_Linear_Address seg off s.CS >>= k) := by
  apply Uniform.getBind _ (fun _ _ => rfl)
  intro s hs
  obtain ⟨r,t,p,hk⟩ := body s hs
  exact ⟨r,t,p,fun z => (specM_bind_run _ _ (access.linear (overlay s z) s.CS
    hs.flat hs.lma)).trans (hk z)⟩

private theorem writeThen {f : BusCpu → BusCpu} {k : Unit → Action Unit}
    (post : ∀ s, Preserves s (f s))
    (same : ∀ s z, f (overlay s z) = overlay (f s) z)
    (rest : Uniform (k ())) : Uniform (modify f >>= k) :=
  (Uniform.modify f post same).bind (fun _ => rest)

private theorem status : Uniform FP87_Status.ES :=
  Uniform.read (v := fun s => fswES s.FP87_Status) fp87StatusES_run (fun _ _ => rfl)

private theorem recordOracles (f : BusCpu → BusCpu) (last : Uniform (modify f)) :
    Uniform (do
      FP87_FDS.assign (← UNSPECIFIED (size := 16))
      FP87_FDP.assign (← UNSPECIFIED (size := 64))
      modify f) := by
  unfold FP87_FDS.assign FP87_FDP.assign
  refine (Uniform.unspecified 16 (by decide)).bind (fun _ => ?_)
  refine writeThen (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl) ?_
  refine (Uniform.unspecified 64 (by decide)).bind (fun _ => ?_)
  exact writeThen (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl) last

variable [inst : Bindings]

theorem Uniform.fdp (env : Walk.PlatformControls inst) : Uniform CPUID_FDP_EXCPTN_ONLY := by
  intro s _
  obtain ⟨v,report⟩ := env.features s CPUID_FDP_EXCPTN_ONLY_Encoding
  refine ⟨_,_,.done v (.refl s),?_⟩
  intro z
  exact cpuidFdpExcptnOnly_run (reportsCPUFeature_of_sameControls
    (s := s) (t := overlay s z) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ report)

private theorem config :
    (liftM (Config.Read.Feature_FIP_Use_Linear_Address (exception := X86.Exception)) :
      Action Bool) = pure Config.Value.Feature_FIP_Use_Linear_Address.value := rfl

theorem Uniform.info (env : Walk.PlatformControls inst) (op modrm : BitVec 8)
    (mem : Bool) (seg : Segment) (off : Addr)
    (valid : mem = true → ∃ a, SegAccess seg off a) :
    Uniform (FP87.Update_Instruction_Info op modrm mem seg off) := by
  unfold FP87.Update_Instruction_Info FP87_FCS.assign FP87_FIP.assign FP87_FDS.assign FP87_FDP.assign
  simp only [config,pure_bind,bind_assoc]
  refine Uniform.getThen _ (fun _ _ => rfl) ?_
  intro s
  refine writeThen (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl) ?_
  cases h : (Config.Value.Feature_FIP_Use_Linear_Address.value : Bool) <;>
    simp only [Bool.false_eq_true,↓reduceIte]
  case' true =>
    refine Uniform.in64 ?_
    simp only [↓reduceIte,bind_assoc,pure_bind]
  all_goals
    refine Uniform.getThen _ (fun _ _ => rfl) ?_
    intro t
    refine writeThen (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl) ?_
    refine status.bind (fun _ => (Uniform.fdp env).bind (fun _ => ?_))
    refine Uniform.ite _ (fun _ => ?_) (fun _ => Uniform.pure ())
    cases mem <;> simp only [Bool.false_eq_true,↓reduceIte]
    · apply recordOracles
      exact Uniform.modify _ (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl)
    · obtain ⟨a,access⟩ := valid rfl
      refine writeThen (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl) ?_
      try with_reducible apply Uniform.linear access
      refine writeThen (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl) ?_
      exact Uniform.modify _ (fun _ => ⟨rfl,rfl,.refl _,id⟩) (fun _ _ => rfl)

end Kernel.Proofs.Direct.UserInstr.Fx
