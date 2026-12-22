import Kernel.Proofs.ServiceTail

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

namespace Shadow
variable {cfg : Ena.Config} {m : Ram} {s t u : Kernel.Proofs.Checked.Ena.Step cfg m}

abbrev Ordinary (off : Nat) : Prop :=
  off + 4 ≤ barSize ∧
  (off = Reg.acqTail ∨ off + 4 ≤ Reg.acqTail ∨ Reg.acqTail + 4 ≤ off) ∧
  ∀ k ∈ triggers, off + 4 ≤ k ∨ k + 4 ≤ off

structure Passive (s t : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  trig : ∀ k ∈ triggers, capture cfg t.ram k = capture cfg s.ram k
  tail : Coherent cfg s.ram Reg.acqTail → Coherent cfg t.ram Reg.acqTail

theorem Passive.refl (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Passive s s := ⟨fun _ _ => rfl,id⟩

theorem Passive.trans (h : Passive s t) (g : Passive t u) : Passive s u :=
  ⟨fun k hk => (g.trig k hk).trans (h.trig k hk),fun c => g.tail (h.tail c)⟩

theorem Passive.branch {p : Prop} [Decidable p] (h : Passive s t) (g : Passive s u) :
    Passive s (if p then t else u) := by split <;> assumption

theorem Passive.write (s : Kernel.Proofs.Checked.Ena.Step cfg m) {off : Nat} (v : Nat) (ho : Ordinary off) :
    Passive s (setReg s off v) := by
  constructor
  · intro k hk
    exact (untouched s ho.1 v (trigger_bound hk).1 (ho.2.2 k hk)).cap
  · intro h
    rcases ho.2.1 with eq | sep
    · subst off
      exact (written s ho.1 v).coherent
    · exact h.frame (untouched s ho.1 v (by decide) sep)

theorem Passive.quiet (h : Passive s t) (e : barEvents cfg s.ram = []) :
    barEvents cfg t.ram = [] := by
  apply no_events_iff.mpr
  intro k hk
  rw [h.trig k hk]
  exact no_events_iff.mp e k hk

theorem Passive.clear (s : Kernel.Proofs.Checked.Ena.Step cfg m) (xs : List Nat)
    (ok : ∀ k ∈ xs, Ordinary k) :
    Passive s (xs.foldl (fun t off => setReg t off 0) s) := by
  induction xs generalizing s with
  | nil => exact .refl _
  | cons k ks ih =>
    exact (Passive.write s 0 (ok k (.head _))).trans
      (ih _ (fun x hx => ok x (.tail _ hx)))

theorem Passive.device (s : Kernel.Proofs.Checked.Ena.Step cfg m) (d : Ena.Device) :
    Passive s { s with nic := d } := ⟨fun _ _ => rfl,id⟩

theorem Passive.reset_device (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : Nat) : Passive s (reset s v) := by
  simp only [reset]
  split
  · refine (Passive.device s _).trans ((Passive.clear _ _ ?_).trans
      (Passive.write _ _ ?_))
    · decide
    · decide
  · split
    · exact (Passive.device s _).trans (Passive.write _ _ (by decide))
    · exact .refl _

theorem Stage.passive (h : Stage s t) : Passive s t :=
  ⟨fun _ hk => (same_of_full h.bar (trigger_bound hk).1).cap,
   fun c => c.frame (same_of_full h.bar (by decide))⟩

theorem handling (s : Kernel.Proofs.Checked.Ena.Step cfg m) (e : MmioWriteEvent) :
    Passive (setReg s e.offset sentinel.toNat) (handle s e) := by
  let a := setReg s e.offset sentinel.toNat
  simp only [handle]
  repeat' first
    | with_reducible apply Passive.branch
    | with_reducible exact Passive.refl a
    | with_reducible exact Passive.reset_device a _
    | with_reducible exact ((Stage.refl a).ctrl _).passive
    | with_reducible exact ((Stage.refl a).notify _ _).passive
    | split

theorem installed_sentinel (s : Kernel.Proofs.Checked.Ena.Step cfg m) {off : Nat} (ho : off ∈ triggers) :
    capture cfg (setReg s off sentinel.toNat).ram off = none := by
  have v := current s (trigger_bound ho).1 (v := sentinel.toNat) (by decide)
  unfold capture
  unfold regWord at v
  cases h : readBytes (setReg s off sentinel.toNat).ram (cfg.mmioBase.toNat + off) 4 with
  | none => rfl
  | some word =>
    rw [h] at v
    change field word 0 4 = sentinel.toNat at v
    change (do
      guard ((field word 0 4).toUInt32 != sentinel)
      pure ⟨off,(field word 0 4).toUInt32⟩) = (none : Option MmioWriteEvent)
    rw [v]
    rfl

theorem acknowledged (s : Kernel.Proofs.Checked.Ena.Step cfg m) (e : MmioWriteEvent)
    (he : e.offset ∈ triggers) (k : Nat) (hk : k ∈ triggers)
    (old : capture cfg s.ram k = none ∨ e.offset = k) :
    capture cfg (handle s e).ram k = none := by
  rw [(handling s e).trig k hk]
  by_cases eq : e.offset = k
  · subst k
    exact installed_sentinel s he
  · have sep : ∀ a ∈ triggers, ∀ b ∈ triggers, a ≠ b → a + 4 ≤ b ∨ b + 4 ≤ a := by decide
    rw [(untouched s (trigger_bound he).1 sentinel.toNat (trigger_bound hk).1
      (sep _ he _ hk eq)).cap]
    exact old.resolve_right eq

theorem handled_tail (s : Kernel.Proofs.Checked.Ena.Step cfg m) (e : MmioWriteEvent)
    (he : e.offset ∈ triggers) (h : Coherent cfg s.ram Reg.acqTail) :
    Coherent cfg (handle s e).ram Reg.acqTail := by
  have b := trigger_bound he
  exact (handling s e).tail (h.frame (untouched s b.1 _ (by decide) b.2))

theorem captured_at {k : Nat} {e : MmioWriteEvent}
    (h : capture cfg m k = some e) : e.offset = k := by
  have valid : Upon (fun x => x.offset = k) (capture cfg m k) := by
    unfold capture
    apply Upon.input
    intro _ _
    apply Upon.checked
    intro _
    exact .some rfl
  exact valid.out h

theorem drain (s : Kernel.Proofs.Checked.Ena.Step cfg m) (xs : List MmioWriteEvent)
    (valid : ∀ x ∈ xs, x.offset ∈ triggers)
    (covers : ∀ k ∈ triggers,
      capture cfg s.ram k = none ∨ ∃ x ∈ xs, x.offset = k) :
    let t := xs.foldl handle s
    barEvents cfg t.ram = [] ∧ (Coherent cfg s.ram Reg.acqTail → Coherent cfg t.ram Reg.acqTail) := by
  induction xs generalizing s with
  | nil =>
    refine ⟨no_events_iff.mpr ?_,id⟩
    intro k hk
    exact (covers k hk).resolve_right (by simp)
  | cons x xs ih =>
    have hx := valid x (.head _)
    have next : ∀ k ∈ triggers,
        capture cfg (handle s x).ram k = none ∨ ∃ e ∈ xs, e.offset = k := by
      intro k hk
      rcases covers k hk with h | ⟨e,he,eq⟩
      · exact .inl (acknowledged s x hx k hk (.inl h))
      · rcases List.mem_cons.mp he with rfl | h
        · exact .inl (acknowledged s _ hx k hk (.inr eq))
        · exact .inr ⟨e,h,eq⟩
    have out := ih (handle s x) (fun e he => valid e (.tail _ he)) next
    exact ⟨out.1,fun h => out.2 (handled_tail s x hx h)⟩

theorem triggers_drained (cfg : Ena.Config) (d : Ena.Device) (m : Ram) :
    let t := (barEvents cfg m).foldl handle (beginStep cfg d m)
    barEvents cfg t.ram = [] ∧ (Coherent cfg m Reg.acqTail → Coherent cfg t.ram Reg.acqTail) := by
  apply drain (beginStep cfg d m)
  · intro e he
    obtain ⟨k,hk,h⟩ := List.mem_filterMap.mp he
    rw [captured_at h]
    exact hk
  · intro k hk
    change capture cfg m k = none ∨ _
    cases h : capture cfg m k with
    | none => exact .inl rfl
    | some e => exact .inr ⟨e,List.mem_filterMap.mpr ⟨k,hk,h⟩,captured_at h⟩

end Shadow

end Kernel.Proofs.Direct.Service
