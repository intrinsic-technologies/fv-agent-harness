import Harness.Proofs.ServiceDecodeProjectInvoke
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

variable {items : List Item} {item : Item} {num : Nat}

def RememberChanges (t : X86.State σ) (j : Nat) :=
  Spills t 10 j ∨ (0x1008a7744 ≤ j ∧ j < 0x1008a7748) ∨
    (0x100de7780 ≤ j ∧ j < 0x100de79a4)

theorem InReply.afterRemember (p : InReply s t pc 0) (r : After t u j x)
    (ch : Changed t.external u.external (RememberChanges t)) : InReply s u j 0 := by
  have := p.spNat
  have := p.args.depth
  exact p.after r ch (by unfold RememberChanges Spills ReplyLocal; intros; omega)

theorem Invoke.remember [Separate σ] [StackModel σ] {tab : Table}
    (w : Invoke t u 0x45e6 j) (h : Contains t.external tab) (names : Seen t.external seen)
    (arg : dword t 7 = BitVec.ofNat 32 i) (lt : i < tab.limit) :
    match Projection.remember tab i seen with
    | none => ∃ b, After t b j 0 ∧ Changed t.external b.external (RememberChanges t)
    | some next => ∃ b, After t b j 1 ∧ Changed t.external b.external (RememberChanges t) ∧
        Seen b.external next := by
  have := w.depth
  have := w.spNat
  have := h.bound
  have d : ∀ {b : X86.State σ} {after n}, RememberDone u b seen after n →
      Changed t.external b.external (RememberChanges t) := by
    intro b after n done
    refine (w.diff.widen (by unfold RememberChanges Spills; intros; omega)).trans (done.delta.widen ?_)
    rintro l (sp | slot | ⟨le,slot⟩)
    · left; unfold Spills at *; omega
    · right; left; exact slot
    · right; right
      have := idSlot_nat (i := seen.length) (by omega)
      unfold SpanAt at slot; omega
  have same : (∃ b, RememberDone u b seen seen 0) →
      ∃ b, After t b j 0 ∧ Changed t.external b.external (RememberChanges t) := by
    rintro ⟨b,r⟩
    exact ⟨b,w.back r.result,d r⟩
  have ok : ∀ {next}, (∃ b, RememberDone u b seen next 1) →
      ∃ b, After t b j 1 ∧ Changed t.external b.external (RememberChanges t) ∧
        Seen b.external next := by
    rintro next ⟨b,r⟩
    exact ⟨b,w.back r.result,d r,r.names⟩
  have lookup := (h.string i lt).move (by omega) w.diff (by unfold TableAway Spills; intros; omega)
  unfold Projection.remember
  generalize (tab.row i).string = candidate at lookup ⊢
  have run := remember_run (w.site rememberFound) w.args
    (names.transport w.diff (by unfold Spills; intros; omega))
    (by rw [dword,w.keep 7 (by decide)]; exact arg) (by omega)
    (fun _ => lookup)
  split at run
  · next z => rw [ite_eq_left z]; exact ok run
  · next nz =>
    rw [ite_eq_right nz]
    cases candidate with
    | none => exact same run
    | some bs =>
      dsimp only at run ⊢
      split at run
      · next good => rw [ite_eq_left good]; exact ok run
      · next bad => rw [ite_eq_right bad]; exact same run

end JobChannel.HTTPS.Agent.ServiceElf.Decode
