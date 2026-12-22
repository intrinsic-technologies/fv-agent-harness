import Kernel.Proofs.FxStateUserInstrStack

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 240000
set_option backward.isDefEq.lazyWhnfCore false

def Sets {α : Type} (ip : Addr) (m : Action α) : Prop :=
  ∀ s, Enabled s → ∃ a r t, RegExit (withNextIP s a) r t ∧
    (∀ x, r = .ok x → a = ip) ∧ ∀ z, m.run (overlay s z) = (r,overlay t z)

variable {ip : Addr} {α β : Type} {m : Action α} {k : α → Action β} {s t : BusCpu}

theorem Preserves.adjust (p : Preserves s t) (a : Addr) :
    Preserves (withNextIP s a) (withNextIP t a) := by
  have same := congrArg (fun u => withNextIP u a) p.regs
  exact ⟨same,rfl,p.flags,p.mxcsr⟩

theorem Enabled.next (h : Enabled s) (a : Addr) : Enabled (withNextIP s a) :=
  ⟨h.cr0,h.cr4,h.flat,h.lma⟩

theorem Uniform.thenSets (first : Uniform m) (cont : ∀ x, Sets ip (k x)) :
    Sets ip (m >>= k) := by
  intro s h
  obtain ⟨_,_,post,run⟩ := first s h
  cases post with
  | done x p =>
    obtain ⟨a,r,t,q,pc,hk⟩ := cont x _ (p.enabled h)
    exact ⟨a,r,t,q.before (p.adjust a),pc,fun z =>
      (specM_bind_run _ _ (run z)).trans (hk z)⟩
  | failed e p =>
    exact ⟨s.Next_IP,_,_,.failed e p,fun _ eq => by contradiction,
      fun z => specM_bind_run_error _ _ (run z)⟩
  | simd p =>
    exact ⟨s.Next_IP,_,_,.simd p,fun _ eq => by contradiction,
      fun z => specM_bind_run_error _ _ (run z)⟩

theorem Sets.thenUniform (first : Sets ip m) (cont : ∀ x, Uniform (k x)) :
    Sets ip (m >>= k) := by
  intro s h
  obtain ⟨a,_,_,post,pc,run⟩ := first s h
  cases post with
  | done x p =>
    obtain ⟨r,t,q,hk⟩ := cont x _ (p.enabled (h.next a))
    exact ⟨a,r,t,q.before p,fun _ _ => pc x rfl,fun z =>
      (specM_bind_run _ _ (run z)).trans (hk z)⟩
  | failed e p =>
    exact ⟨a,_,_,.failed e p,fun _ eq => by contradiction,
      fun z => specM_bind_run_error _ _ (run z)⟩
  | simd p =>
    exact ⟨a,_,_,.simd p,fun _ eq => by contradiction,
      fun z => specM_bind_run_error _ _ (run z)⟩

theorem Sets.next (ip : Addr) : Sets ip (modify ({ · with Next_IP := ip })) :=
  fun s _ => ⟨ip,_,_,.done () (.refl (withNextIP s ip)),fun _ _ => rfl,fun _ => rfl⟩

theorem Sets.invalid (ip : Addr) : Sets ip (liftM (Report_Invalid_Opcode (α := α))) :=
  fun s _ => ⟨s.Next_IP,_,_,.failed (e := Prefix.ud) (.trap ⟨UD_Exception,0,0⟩ (by decide))
    (.refl s),fun _ eq => by contradiction,fun _ => rfl⟩

theorem Sets.unavailable (ip : Addr) : Sets ip (liftM (Report_Not_Available_Exception (α := α))) :=
  fun s _ => ⟨s.Next_IP,_,_,.failed (.trap ⟨NM_Exception,0,0⟩ (by decide)) (.refl s),
    fun _ eq => by contradiction,fun _ => rfl⟩

theorem Sets.guard (c : Instruction_Context) {m : Action Unit} (h : Sets ip m) :
    Sets ip (do
      if c.lock_prefix_present then liftM Report_Invalid_Opcode
      if !(← FP87.Is_Enabled) then liftM Report_Not_Available_Exception
      m) := by
  intro s hs
  cases lock : c.lock_prefix_present
  · obtain ⟨a,r,t,p,pc,run⟩ := h s hs
    refine ⟨a,r,t,p,pc,?_⟩
    intro z
    have ok : Prelude.CR0.SSEEnabled (overlay s z).CR0 := by
      change Prelude.CR0.SSEEnabled s.CR0
      rw [hs.cr0]
      exact ⟨rfl,rfl⟩
    simp only [Bool.false_eq_true,↓reduceIte]
    exact (specM_bind_run _ _ (isEnabled_run ok)).trans (run z)
  · exact ⟨s.Next_IP,_,_,.failed (e := Prefix.ud) (.trap ⟨UD_Exception,0,0⟩ (by decide))
      (.refl s),fun _ eq => by contradiction,fun _ => rfl⟩

theorem Sets.fninit (ip : Addr) (c : Instruction_Context) : Sets ip (Instructions.FNINIT ip c) :=
  Sets.guard c ((Sets.next ip).thenUniform (fun _ => Uniform.fninit))

theorem Sets.fnclex (ip : Addr) (c : Instruction_Context) : Sets ip (Instructions.FNCLEX ip c) :=
  Sets.guard c ((Sets.next ip).thenUniform (fun _ => Uniform.fnclex))

theorem Sets.obsolete (ip : Addr) (c : Instruction_Context) :
    Sets ip (Instructions.Obsolete_X87_NOP ip c) :=
  Sets.guard c ((Sets.next ip).thenUniform (fun _ => Uniform.pure ()))

end Kernel.Proofs.Direct.UserInstr.Fx
