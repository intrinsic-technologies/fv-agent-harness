import Harness.Proofs.IrqCsTerminal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
open X86 X86.Machine X86.Runtime X86.Helpers Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware

private theorem sysretMode : Stable In_64Bit_Mode := by
  intro s t rel
  cases rel with
  | same => exact ⟨_, rfl, .same _⟩
  | live ok =>
    obtain ⟨left, right⟩ := ok.long
    rw [left, right]
    exact ⟨_, rfl, .live _ ok⟩

private theorem sysretReject {α : Type} {a : X86.Result α}
    {k : α → SpecM X86.Exception ICpu Unit}
    (fail : ∃ e, a = .error e) : Terminal (liftM a >>= k) := by
  obtain ⟨e, rfl⟩ := fail
  exact fun _ t rel => ⟨t, rfl, rel.outcome _⟩

private theorem sysretIf (c : Prop) [Decidable c] {a b : SpecM X86.Exception ICpu Unit}
    (left : c → Terminal a) (right : ¬ c → Terminal b) :
    Terminal (if c then a else b) := by
  split
  · exact left ‹_›
  · exact right ‹_›

private def sysretPair (x y : Except (Runtime.Error X86.Exception) Unit × ICpu) : Prop :=
  y.1 = x.1 ∧ Outcome x.1 x.2 y.2

private theorem sysretCaches {k : ICpu → SpecM X86.Exception ICpu Unit}
    (h : ∀ s, Ready s → ∀ a lo hi, sysretPair
      ((k {s with CS := cached a lo hi s.CS}).run s)
      ((k {s with CS := initializedCs (cached a lo hi s.CS)}).run (gate s))) :
    Terminal (get >>= k) := by
  intro s t rel
  cases rel with
  | same => exact ⟨_, rfl, (Aligned.same _).outcome _⟩
  | live ok =>
    obtain ⟨a,lo,hi,hcs⟩ := ok.cs
    have pair := h s ok a lo hi
    rw [← hcs] at pair
    change sysretPair ((k s).run s) ((k (gate s)).run (gate s)) at pair
    exact ⟨((k (gate s)).run (gate s)).2, Prod.ext pair.1 rfl, pair.2⟩

private theorem sysretAdvance {α : Type} {a b : SpecM X86.Exception ICpu α}
    {f g : α → SpecM X86.Exception ICpu Unit} {s t u v : ICpu} {x y : α}
    (left : a.run s = (.ok x, u)) (right : b.run t = (.ok y, v))
    (next : sysretPair ((f x).run u) ((g y).run v)) :
    sysretPair ((a >>= f).run s) ((b >>= g).run t) := by
  rw [X86Proofs.specM_bind_run _ _ left, X86Proofs.specM_bind_run _ _ right]
  exact next

private def sysretLow : InitializedBits 64 → BitVec 64
  | ⟨lo, _⟩ => lo

private theorem sysretRefresh {s t : ICpu} (a : Bool)
    (mask : masked s a (sysretLow s.CS.descriptor) (sysretLow s.CS.descriptor_high) = s)
    (full : filled s (sysretLow s.CS.descriptor) (sysretLow s.CS.descriptor_high) = t) : Related s t := by
  have h := Related.refresh s a (sysretLow s.CS.descriptor) (sysretLow s.CS.descriptor_high)
  rw [mask, full] at h
  exact h

private theorem sysretPrivilege (n : BitVec 16) :
    ((BitVec.extractLsb' 0 2 (n ||| 3#16)).toNat : Int) = 3 := by
  have h : BitVec.extractLsb' 0 2 (n ||| 3#16) = 3#2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  rw [h]
  rfl

open scoped X86.Runtime.Syntax in
private def sysretShadowOn (s : ICpu) : Bool :=
  if ((BitSlice.get s.CR4 23 1 == 1) and (BitSlice.get s.CR0 0 1 == 1) and
      (BitSlice.get s.RFLAGS 17 1 == 0)) then s.IA32_U_CET.SH_STK_EN == 1 else false

private theorem sysretShadowRun (s : ICpu) :
    (CET.Is_Shadow_Stack_Enabled 3).run s = (.ok (sysretShadowOn s), s) := by
  unfold CET.Is_Shadow_Stack_Enabled sysretShadowOn
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_rfl
  split <;> rfl

private theorem sysretStack {s t : ICpu} {k : Bool → SpecM X86.Exception ICpu Unit}
    (rel : Related s t) (hc : s.CPL = 3)
    (run : ∀ b (u : ICpu) c, (k b).run {u with CS := c} =
      (.ok (), {((k b).run u).2 with CS := c}))
    (kept : ∀ b (u : ICpu), ((k b).run u).2.CS = u.CS) :
    sysretPair ((CET.Is_Shadow_Stack_Enabled s.CPL >>= k).run s)
      ((CET.Is_Shadow_Stack_Enabled t.CPL >>= k).run t) := by
  have cpl : t.CPL = s.CPL := by cases rel <;> rfl
  have enabled : sysretShadowOn t = sysretShadowOn s := by cases rel <;> rfl
  rw [cpl, hc, X86Proofs.specM_bind_run _ _ (sysretShadowRun s),
    X86Proofs.specM_bind_run _ _ (sysretShadowRun t), enabled]
  let b := sysretShadowOn s
  have ok (u : ICpu) : ((k b).run u).1 = .ok () := congrArg Prod.fst (run b u u.CS)
  unfold sysretPair
  rw [ok, ok]
  exact ⟨rfl, rel.update (fun u => ((k b).run u).2)
    (fun u c => congrArg Prod.snd (run b u c)) (kept b)⟩

local macro "sysret_next" : tactic =>
  `(tactic| (
    with_reducible apply Terminal.bind
    · exact Stable.frame (fun _ _ => rfl) (fun _ => rfl)
    intro))

theorem Checked.X86.Instructions.Operations.SYSRET (L : LayoutConfig)
    (sb : StaticPlatformBindings) (tsc : BitVec 64)
    (valid : IrqBindings L sb) (width : Int) :
    letI := mkStepBindings sb tsc
    Terminal (_root_.X86.Instructions.Operations.SYSRET width) := by
  letI := mkStepBindings sb tsc
  have _ := valid
  unfold _root_.X86.Instructions.Operations.SYSRET
  dsimp only
  with_reducible apply Terminal.bind
  · exact Stable.check _
  intro
  with_reducible apply Terminal.bind
  · exact sysretMode
  intro
  with_reducible apply Terminal.inspect
  · exact fun _ _ _ _ => rfl
  intro
  with_reducible apply sysretIf
  · intro
    with_reducible apply sysretReject
    exact ⟨_, rfl⟩
  intro
  with_reducible apply Terminal.inspect
  · exact fun _ _ _ _ => rfl
  intro
  with_reducible apply sysretIf
  · intro
    sysret_next
    with_reducible apply sysretReject
    exact ⟨_, rfl⟩
  intro
  with_reducible apply Terminal.bind
  · with_reducible apply Stable.branch
    · intro
      with_reducible apply Stable.bind
      · exact Stable.frame (fun _ _ => rfl) (fun _ => rfl)
      intro
      with_reducible apply Stable.bind
      · exact Stable.frame (fun _ _ => rfl) (fun _ => rfl)
      intro
      with_reducible apply Stable.bind
      · exact Stable.resultEmpty _
      intro
      exact Stable.ret _
    · intro
      exact Stable.ret _
  intro
  with_reducible apply sysretIf
  · intro
    sysret_next
    with_reducible apply sysretReject
    exact ⟨_, rfl⟩
  intro
  with_reducible apply sysretIf
  case' left => intro
  case' right =>
    intro
    sysret_next
  all_goals
    sysret_next
    sysret_next
    sysret_next
    sysret_next
    with_reducible apply sysretCaches
    intro s ok a lo hi
    iterate 16 (refine sysretAdvance rfl rfl ?_)
    refine sysretAdvance
      (JobChannel.HTTPS.Agent.Low.Trap.branchFar_run_ia32e s _ _ ok.pe ok.lma)
      (JobChannel.HTTPS.Agent.Low.Trap.branchFar_run_ia32e (gate s) _ _ ok.pe ok.lma) ?_
    refine sysretAdvance rfl rfl ?_
    with_reducible apply sysretStack
    · dsimp only [cached, initializedCs, initialized64,
        InitializedBits.empty, InitializedBits.ofValue, InitializedBits.writeSlice]
      apply sysretRefresh a
      · dsimp only [masked, cached, sysretLow]
        cases a <;> rfl
      · dsimp only [filled, cached, initializedCs, initialized64, InitializedBits.ofValue, sysretLow]
        rfl
    · exact sysretPrivilege _
    · intro b u c
      cases b <;> rfl
    · intro b u
      cases b <;> rfl

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
