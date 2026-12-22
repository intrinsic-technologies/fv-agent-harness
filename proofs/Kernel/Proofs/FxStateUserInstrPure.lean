import Kernel.Proofs.FxStateUserInstrRegs
import Kernel.Proofs.FxStateUserInstrMxcsr

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 310000
set_option backward.isDefEq.lazyWhnfCore false

abbrev Action := Runtime.SpecM X86.Exception BusCpu

def overlay (s z : BusCpu) : BusCpu :=
  {s with external := z.external, traceEventsRev := z.traceEventsRev}

structure Enabled (s : BusCpu) : Prop where
  cr0 : s.CR0 = 0x80010033
  cr4 : s.CR4 = 0x620
  flat : FlatCode64 s.CS
  lma : s.IA32_EFER.LMA = 1

theorem Enabled.mode {s : BusCpu} (h : Enabled s) : In64BitMode s :=
  in64BitMode_of_flatCode64 h.flat h.lma

structure Preserves (s t : BusCpu) : Prop where
  regs : assign s t = t
  next : t.Next_IP = s.Next_IP
  flags : SafeFlags s.RFLAGS t.RFLAGS
  mxcsr : KeepsMX s t

inductive Stops : Prefix.Error → Prop
  | gap (msg : String) (tag : msg.startsWith "unimplemented feature: " = true) :
      Stops (.externalFailure msg)
  | trap (info : Exception_Info)
      (vector : info.vector ∈ ([6,7,12,13,14,16,17,19] : List Int)) :
      Stops (.raised (.Exception_Info info))

inductive RegExit (s : BusCpu) {α : Type} : Result α → BusCpu → Prop
  | done (a : α) {t : BusCpu} (p : Preserves s t) : RegExit s (.ok a) t
  | failed {e : Prefix.Error} {t : BusCpu} (cause : Stops e) (p : Preserves s t) :
      RegExit s (.error e) t
  | simd {t : BusCpu} (p : Preserves s t) : RegExit s (.error xm) (cleared t)

def At {α : Type} (m : Action α) (s : BusCpu) : Prop :=
  ∃ r t, RegExit s r t ∧ ∀ z, m.run (overlay s z) = (r,overlay t z)

def Uniform {α : Type} (m : Action α) : Prop := ∀ s, Enabled s → At m s

variable {s t u : BusCpu} {α β : Type} {m : Action α} {k : α → Action β}

theorem Preserves.refl (s : BusCpu) : Preserves s s := ⟨rfl,rfl,.refl _,id⟩

theorem Preserves.trans (p : Preserves s t) (q : Preserves t u) : Preserves s u := by
  have eq := congrArg (fun y => assign y u) p.regs
  exact ⟨eq.trans q.regs,q.next.trans p.next,p.flags.trans q.flags,fun h => q.mxcsr (p.mxcsr h)⟩

theorem Preserves.enabled (p : Preserves s t) (h : Enabled s) : Enabled t := by
  rw [← p.regs]
  exact ⟨h.cr0,h.cr4,h.flat,h.lma⟩

theorem RegExit.before {r : Result α} (q : RegExit t r u) (p : Preserves s t) :
    RegExit s r u := by
  cases q with
  | done a f => exact .done a (p.trans f)
  | failed e f => exact .failed e (p.trans f)
  | simd f => exact .simd (p.trans f)

theorem At.bind (a : At m s) (b : ∀ x t, Preserves s t → At (k x) t) :
    At (m >>= k) s := by
  obtain ⟨_,_,post,run⟩ := a
  cases post with
  | done x p =>
    obtain ⟨_,_,exit,cont⟩ := b x _ p
    exact ⟨_,_,exit.before p,fun z => (specM_bind_run _ _ (run z)).trans (cont z)⟩
  | failed e p =>
    exact ⟨_,_,.failed e p,fun z => specM_bind_run_error _ _ (run z)⟩
  | simd p =>
    exact ⟨_,_,.simd p,fun z => specM_bind_run_error _ _ (run z)⟩

theorem Uniform.bind (a : Uniform m) (b : ∀ x, Uniform (k x)) : Uniform (m >>= k) :=
  fun s hs => (a s hs).bind (fun x t f => b x t (f.enabled hs))

theorem Uniform.pure (x : α) : Uniform (pure x) :=
  fun s _ => ⟨_,s,.done x (.refl _),fun _ => rfl⟩

theorem Uniform.ite (p : Prop) [Decidable p] {x y : Action α}
    (hx : p → Uniform x) (hy : ¬p → Uniform y) :
    Uniform (if p then x else y) := by
  split
  · exact hx (by assumption)
  · exact hy (by assumption)

theorem Uniform.getBind (f : BusCpu → Action α)
    (same : ∀ s z, f (overlay s z) = f s) (body : ∀ s, Enabled s → At (f s) s) :
    Uniform (get >>= f) := by
  intro s hs
  obtain ⟨r,t,p,run⟩ := body s hs
  refine ⟨r,t,p,?_⟩
  intro z
  change (f (overlay s z)).run (overlay s z) = _
  rw [same,run]

theorem Uniform.modify (f : BusCpu → BusCpu)
    (post : ∀ s, Preserves s (f s)) (same : ∀ s z, f (overlay s z) = overlay (f s) z) :
    Uniform (modify f) := by
  intro s _
  refine ⟨_,_,.done () (post s),?_⟩
  intro z
  change (Except.ok (),f (overlay s z)) = _
  rw [same]

theorem Uniform.read {v : BusCpu → α} (run : ∀ s, m.run s = (.ok (v s),s))
    (same : ∀ s z, v (overlay s z) = v s) : Uniform m := by
  intro s _
  refine ⟨_,_,.done (v s) (.refl _),?_⟩
  intro z
  rw [run,same]

theorem Uniform.value {v : α} (run : ∀ s, m.run s = (.ok v,s)) : Uniform m :=
  fun s _ => ⟨_,s,.done v (.refl _),fun z => run (overlay s z)⟩

theorem Uniform.lift {a : Except (Runtime.Error Empty) α} {v : α} (h : a = .ok v) :
    Uniform (liftM a) := Uniform.value (liftM_run_of_ok h)

theorem Uniform.unspecified (size : Int) (ok : 0 ≤ size) :
    Uniform (X86.UNSPECIFIED (size := size)) := by
  intro s _
  refine ⟨_,_,.done (s.oracle.take size.toNat).1
    (t := {s with oracle := (s.oracle.take size.toNat).2}) ⟨rfl,rfl,.refl _,id⟩,?_⟩
  intro z
  rw [unspecified_run,ite_eq_left ok]
  rfl

end Kernel.Proofs.Direct.UserInstr.Fx
