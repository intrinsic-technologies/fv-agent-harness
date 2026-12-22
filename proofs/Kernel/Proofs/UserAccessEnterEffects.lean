import Kernel.Proofs.UserAccessStackRun
import Kernel.Proofs.UserInstrEffects

namespace Kernel.Proofs.Direct.UserAccess.Enter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open UserInstr (MemEffect)
open UserInstr.Prefix (SM Variant)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false
set_option pp.maxSteps 350

structure Ready (inst : Bindings) (i : Fin 16) (s : BusCpu) : Prop extends StackReady inst i s where
  raw : ∀ off, SegmentOK s.SS off off

def Pass {α : Type} (i : Fin 16) (s : BusCpu) (a : SM α) : Prop :=
  ∃ (r : Except Fault α) (e : MemEffect), Confined i e.stores ∧
    (∀ err, r = .error err → DataFault err) ∧ ∀ z, Variant i s z → a.run z = (r,e.apply z)

def compose (e f : MemEffect) : MemEffect :=
  ⟨f.oracle,f.events ++ e.events,e.stores ++ f.stores⟩

variable {s z : BusCpu} {i : Fin 16} {e f : MemEffect}
  {α β : Type} {a b : SM α}

theorem confined (h : Confined i e.stores) (k : Confined i f.stores) :
    Confined i (compose e f).stores := by
  intro x hx
  rcases List.mem_append.mp hx with h₁ | h₂
  · exact h x h₁
  · exact k x h₂

theorem apply_compose (s : BusCpu) (e f : MemEffect) :
    f.apply (e.apply s) = (compose e f).apply s := by
  simp only [MemEffect.apply,compose,storeBytes,List.map_append,List.append_assoc,List.foldl_append]

theorem stack_compose (s : BusCpu) (e f : MemEffect) (regs : Runtime.Array 32 Addr) :
    stackOut (e.apply s) regs f.oracle f.events f.stores =
      stackOut s regs (compose e f).oracle (compose e f).events (compose e f).stores :=
  congrArg (fun z : BusCpu => {z with GPR := regs}) (apply_compose s e f)

theorem variant (hz : Variant i s z) (h : Confined i e.stores) :
    Variant i (e.apply s) (e.apply z) := by
  obtain ⟨st,m,ev,ha,rfl⟩ := hz
  have r := h.replay s st m ev
  apply variantReplay (es := ev) _ ha
  exact ⟨(List.append_assoc _ _ _).symm,rfl,r.uart,r.stores,r.bytes⟩

theorem Pass.done (v : α) (run : ∀ z, Variant i s z → a.run z = (.ok v,z)) : Pass i s a := by
  refine ⟨.ok v,⟨s.oracle,[],[]⟩,by simp [Confined],fun _ eq => by contradiction,?_⟩
  intro z hz
  rw [run z hz]
  obtain ⟨_,_,_,_,rfl⟩ := hz
  rfl

theorem Pass.pure (v : α) : Pass i s (pure v) := .done v (fun _ _ => rfl)

theorem Pass.lift (p : Pass i s b)
    (eq : ∀ z, Variant i s z → a.run z = b.run z) : Pass i s a := by
  obtain ⟨r,e,hc,f,run⟩ := p
  exact ⟨r,e,hc,f,fun z hz => (eq z hz).trans (run z hz)⟩

theorem liftStack {a b : SM Unit} (p : StackRun i s b)
    (eq : ∀ z, Variant i s z → a.run z = b.run z) : StackRun i s a := by
  obtain ⟨r,regs,o,ev,ops,hc,f,run⟩ := p
  exact ⟨r,regs,o,ev,ops,hc,f,fun z hz => (eq z hz).trans (run z hz)⟩

variable [inst : Bindings]

theorem Ready.apply (h : Ready inst i s) (hc : Confined i e.stores) : Ready inst i (e.apply s) :=
  ⟨⟨h.toAccessState.update rfl (hc.protectedFrame s.external) (hc.backed s.external h.backed),
    h.stack,h.code,h.data,h.cs⟩,h.raw⟩

theorem Pass.bind (h : Ready inst i s) {k : α → SM β}
    (p : Pass i s a) (rest : ∀ x t, Ready inst i t → Pass i t (k x)) :
    Pass i s (a >>= k) := by
  obtain ⟨r,e,he,err,run⟩ := p
  cases r with
  | error y =>
    exact ⟨.error y,e,he,fun _ eq => by cases eq; exact err y rfl,
      fun z hz => specM_bind_run_error _ _ (run z hz)⟩
  | ok x =>
    obtain ⟨out,f,hf,bad,later⟩ := rest x _ (h.apply (e := e) he)
    refine ⟨out,compose e f,confined he hf,bad,?_⟩
    intro z hz
    rw [specM_bind_run _ _ (run z hz),later _ (variant (e := e) hz he),apply_compose]

theorem Pass.finish (h : Ready inst i s) {k : α → SM Unit}
    (p : Pass i s a) (rest : ∀ x t, Ready inst i t → StackRun i t (k x)) :
    StackRun i s (a >>= k) := by
  obtain ⟨r,e,he,err,run⟩ := p
  cases r with
  | error y =>
    refine ⟨.error y,s.GPR,e.oracle,e.events,e.stores,he,
      fun _ eq => by cases eq; exact err y rfl,?_⟩
    intro z hz
    rw [specM_bind_run_error _ _ (run z hz)]
    obtain ⟨_,_,_,_,rfl⟩ := hz
    rfl
  | ok x =>
    obtain ⟨out,regs,o,ev,ops,hf,bad,later⟩ := rest x _ (h.apply (e := e) he)
    let f : MemEffect := ⟨o,ev,ops⟩
    refine ⟨out,regs,o,ev ++ e.events,e.stores ++ ops,confined (e := e) (f := f) he hf,bad,?_⟩
    intro z hz
    rw [specM_bind_run _ _ (run z hz),later _ (variant (e := e) hz he)]
    exact congrArg (fun t => (out,t)) (stack_compose z e f regs)

theorem Pass.loop (h : Ready inst i s) (xs : List Int) (init : α)
    (body : Int → α → SM (ForInStep α))
    (step : ∀ x p t, Ready inst i t → Pass i t (body x p)) :
    Pass i s (forIn xs init body) := by
  induction xs generalizing init s with
  | nil => exact .pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine Pass.bind h (step x init s h) ?_
    intro p t ht
    cases p with
    | done _ => exact .pure _
    | yield p => exact ih ht p

end Kernel.Proofs.Direct.UserAccess.Enter
