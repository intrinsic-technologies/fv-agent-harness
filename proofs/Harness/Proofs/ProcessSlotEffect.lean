import Harness.Proofs.ProcessSlotTransport
import X86Proofs.Program.Compose

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86Proofs

def SimpleWrite : Write → Prop
  | @Write.mk n (.reg r) _ => n = 64 ∧ r.toNat < 16
  | @Write.mk _ (.mem _) _ => True
  | _ => False

def flagOutcome (fe : StatusFlagsOutcome) : Nat → Option Bool
  | 0 => fe.CF
  | 2 => fe.PF
  | 4 => fe.AF
  | 6 => fe.ZF
  | 7 => fe.SF
  | 11 => fe.OF
  | _ => none

def after (known : Nat → Bool) (e : Effect) : Nat → Bool := fun i =>
  if i = 10 then known i
  else match e.flags with
    | none => known i
    | some fe => (flagOutcome fe i).isSome

private theorem mem_reg {e : Effect} {r : BitVec 5} (h : Component.reg r ∈ e.components) :
    ∃ w ∈ e.writes, w.component = .reg r := by
  unfold Effect.components at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨w,hw,eq⟩ := List.mem_map.mp h
      exact ⟨w,hw,eq⟩
    · split at h <;> simp at h
  · simp at h

private theorem not_flags {e : Effect} (h : e.flags = none) : Component.flags ∉ e.components := by
  unfold Effect.components
  rw [h]
  intro m
  rcases List.mem_append.mp m with m | m
  · rcases List.mem_append.mp m with m | m
    · obtain ⟨w,_,eq⟩ := List.mem_map.mp m
      cases w with
      | mk dst val => cases dst <;> simp [Write.component, Operand.component] at eq
    · simp at m
  · simp at m

private theorem simple_not_df {e : Effect} (simple : ∀ w ∈ e.writes, SimpleWrite w) :
    Component.df ∉ e.components := by
  unfold Effect.components
  intro m
  rcases List.mem_append.mp m with m | m
  · rcases List.mem_append.mp m with m | m
    · obtain ⟨w,hw,eq⟩ := List.mem_map.mp m
      have sw := simple w hw
      cases w with
      | mk dst val =>
        cases dst <;> simp [SimpleWrite, Write.component, Operand.component] at sw eq
    · split at m <;> simp at m
  · simp at m

private theorem simple_not_xmm {e : Effect} (simple : ∀ w ∈ e.writes, SimpleWrite w)
    (r : BitVec 5) : Component.xmm r ∉ e.components := by
  unfold Effect.components
  intro m
  rcases List.mem_append.mp m with m | m
  · rcases List.mem_append.mp m with m | m
    · obtain ⟨w,hw,eq⟩ := List.mem_map.mp m
      have sw := simple w hw
      cases w with
      | mk dst val =>
        cases dst <;> simp [SimpleWrite, Write.component, Operand.component] at sw eq
    · split at m <;> simp at m
  · simp at m

private theorem simple_not_mxcsr {e : Effect} (simple : ∀ w ∈ e.writes, SimpleWrite w) :
    Component.mxcsr ∉ e.components := by
  unfold Effect.components
  intro m
  rcases List.mem_append.mp m with m | m
  · rcases List.mem_append.mp m with m | m
    · obtain ⟨w,hw,eq⟩ := List.mem_map.mp m
      have sw := simple w hw
      cases w with
      | mk dst val =>
        cases dst <;> simp [SimpleWrite, Write.component, Operand.component] at sw eq
    · split at m <;> simp at m
  · simp at m

private theorem regIndex (g : Fin 16) : (BitVec.ofNat 5 g.val).toNat = g.val := by
  simp only [BitVec.toNat_ofNat]
  omega

theorem RegAgree.mono {σ τ : Type} {s : X86.State σ} {u : X86.State τ} {k k' : Nat → Bool}
    (le : ∀ i, k' i = true → k i = true) (h : RegAgree k s u) : RegAgree k' s u :=
  { h with flags := fun i t => h.flags i ⟨t.1,le i t.2⟩ }

variable {σ τ : Type} [PhysicalMemory σ] [MemoryLayout σ] [PhysicalMemory τ] [MemoryLayout τ]
  {known : Nat → Bool} {e : Effect} {s s' : X86.State σ} {u u' : X86.State τ}

omit [MemoryLayout σ] in
private theorem gpr_kept {t t' : X86.State σ} {g : Fin 16}
    (h : (Component.reg (BitVec.ofNat 5 g.val)).Agrees t t') :
    t'.GPR[g.val]'(by omega) = t.GPR[g.val]'(by omega) := by
  unfold Component.Agrees at h
  simp only [gprIndex, Fin.getElem_fin, regIndex] at h
  exact h

omit [MemoryLayout σ] in
private theorem gpr_written {t : X86.State σ} {g : Fin 16} {v : BitVec 64}
    (h : (Operand.reg (n := 64) (BitVec.ofNat 5 g.val)).read t = v) :
    t.GPR[g.val]'(by omega) = v := by
  unfold Operand.read at h
  simp only [gprIndex, Fin.getElem_fin, regIndex] at h
  exact h

omit [MemoryLayout σ] in
private theorem df_kept {t t' : X86.State σ} (h : Component.df.Agrees t t') :
    BitVec.getLsbD t'.RFLAGS 10 = BitVec.getLsbD t.RFLAGS 10 := by
  unfold Component.Agrees dfBit at h
  have := congrArg (fun b : BitVec 1 => b.getLsbD 0) h
  simpa using this

theorem RegAgree.effect (simple : ∀ w ∈ e.writes, SimpleWrite w)
    (h : RegAgree known s u) (hs : e.Holds s s') (hu : e.Holds u u') :
    RegAgree (after known e) s' u' where
  rip := hs.rip.trans hu.rip.symm
  gpr := by
    intro g
    by_cases m : Component.reg (BitVec.ofNat 5 g.val) ∈ e.components
    · obtain ⟨w,hw,eq⟩ := mem_reg m
      have sw := simple w hw
      have ws := (Write.allHold_iff.mp hs.writes) w hw
      have wu := (Write.allHold_iff.mp hu.writes) w hw
      cases w with
      | mk dst val =>
        cases dst with
        | reg r =>
          simp only [SimpleWrite] at sw
          obtain ⟨n64,_⟩ := sw
          subst n64
          simp only [Write.component, Operand.component, Component.reg.injEq] at eq
          subst eq
          exact (gpr_written ws).trans (gpr_written wu).symm
        | mem a => simp [Write.component, Operand.component] at eq
        | _ => simp [SimpleWrite] at sw
    · rw [gpr_kept (hs.agrees.agree _ m rfl), gpr_kept (hu.agrees.agree _ m rfl)]
      exact h.gpr g
  flags := by
    intro i ⟨bit,k⟩
    simp only [flagBits, List.mem_cons, List.mem_nil_iff, or_false] at bit
    by_cases d : i = 10
    · subst d
      simp only [after] at k
      rw [df_kept (hs.agrees.agree _ (simple_not_df simple) rfl),
        df_kept (hu.agrees.agree _ (simple_not_df simple) rfl)]
      exact h.flags 10 ⟨by simp [flagBits],k⟩
    simp only [after, ite_eq_right d] at k
    cases hf : e.flags with
    | none =>
      simp only [hf] at k
      have ks := hs.agrees.agree _ (not_flags hf) rfl
      have ku := hu.agrees.agree _ (not_flags hf) rfl
      unfold Component.Agrees StatusFlags.ofRFLAGS at ks ku
      simp only [StatusFlags.mk.injEq] at ks ku
      have old := h.flags i ⟨by simp only [flagBits, List.mem_cons, List.mem_nil_iff, or_false]; omega,k⟩
      rcases bit with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rw [ks.1,ku.1]; exact old
      · rw [ks.2.1,ku.2.1]; exact old
      · rw [ks.2.2.1,ku.2.2.1]; exact old
      · rw [ks.2.2.2.1,ku.2.2.2.1]; exact old
      · rw [ks.2.2.2.2.1,ku.2.2.2.2.1]; exact old
      · exact absurd rfl d
      · rw [ks.2.2.2.2.2,ku.2.2.2.2.2]; exact old
    | some fe =>
      simp only [hf] at k
      have fs := hs.flags
      have fu := hu.flags
      simp only [Effect.FlagsHold, hf] at fs fu
      unfold StatusFlagsOutcome.Allows StatusFlags.ofRFLAGS at fs fu
      rcases bit with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · simp only [flagOutcome] at k
        obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp k
        have a := fs.1; have b := fu.1
        rw [hv] at a b
        exact (show _ = v from a).trans (show _ = v from b).symm
      · simp only [flagOutcome] at k
        obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp k
        have a := fs.2.1; have b := fu.2.1
        rw [hv] at a b
        exact (show _ = v from a).trans (show _ = v from b).symm
      · simp only [flagOutcome] at k
        obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp k
        have a := fs.2.2.1; have b := fu.2.2.1
        rw [hv] at a b
        exact (show _ = v from a).trans (show _ = v from b).symm
      · simp only [flagOutcome] at k
        obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp k
        have a := fs.2.2.2.1; have b := fu.2.2.2.1
        rw [hv] at a b
        exact (show _ = v from a).trans (show _ = v from b).symm
      · simp only [flagOutcome] at k
        obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp k
        have a := fs.2.2.2.2.1; have b := fu.2.2.2.2.1
        rw [hv] at a b
        exact (show _ = v from a).trans (show _ = v from b).symm
      · exact absurd rfl d
      · simp only [flagOutcome] at k
        obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp k
        have a := fs.2.2.2.2.2; have b := fu.2.2.2.2.2
        rw [hv] at a b
        exact (show _ = v from a).trans (show _ = v from b).symm
  xmm := by
    intro g
    have ks := hs.agrees.agree _ (simple_not_xmm simple (BitVec.ofNat 5 g.val)) rfl
    have ku := hu.agrees.agree _ (simple_not_xmm simple (BitVec.ofNat 5 g.val)) rfl
    unfold Component.Agrees at ks ku
    simp only [xmmIndex, Fin.getElem_fin, regIndex] at ks ku
    rw [ks,ku]
    exact h.xmm g
  mxcsr := by
    have ks := hs.agrees.agree _ (simple_not_mxcsr simple) rfl
    have ku := hu.agrees.agree _ (simple_not_mxcsr simple) rfl
    unfold Component.Agrees at ks ku
    rw [ks,ku]
    exact h.mxcsr

theorem Agree.mono {home : JobChannel.Startup.Window.Home} {live : JobChannel.Startup.Window.Present}
    {p : Fin 16} {k k' : Nat → Bool} {s : JobChannel.Startup.Virtual.Cpu home live} {x : Kernel.Spec.Platform.PlatformState}
    (le : ∀ i, k' i = true → k i = true) (h : Agree p k s x) : Agree p k' s x :=
  ⟨h.regs.mono le,h.bytes⟩

end Harness.Proofs.ProcessSlotTransport
