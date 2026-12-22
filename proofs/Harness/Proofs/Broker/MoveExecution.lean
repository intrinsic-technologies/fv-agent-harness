import Harness.Proofs.Broker.MoveArgs

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary.Mover

open _root_.JobChannel.Harness
variable [DataModel σ] {origin a b : X86.State σ} {i j k n : Nat} {x v : Word}
  {img : ByteArray} {vs : List Word} {d left raw : Bytes} {signals : List Signal}
variable {q : Args}

structure KernelReply (s t : X86.State σ) (v : Word) (left : Bytes) : Prop where
  ready : ReadyToStep t
  rip : t.RIP = s.RIP + 2
  result : gpr t 0 = v
  saved : Keep s t [0,1,11]
  change : Change s t (gpr s 6).toNat
    ((gpr s 6).toNat + (if gpr s 0 = 0 then copied s v else 0))
  supplied : gpr s 0 = 0 → Resident t.external (gpr s 6) (left.take (copied s v))

structure End (σ : Type) where
  state : X86.State σ
  remaining : Bytes
  unused : List Signal
  returned : Bool

inductive Actual (origin : X86.State σ) :
    X86.State σ → Bytes → List Signal → List Attempt → End σ → Prop
  | cpu {s t : X86.State σ} {left : Bytes} {rs : List Signal} {xs : List Attempt} {z : End σ} :
      ¬ GatePC s.RIP → s.RIP ≠ stackTop origin → stepTo s t →
      Actual origin t left rs xs z → Actual origin s left rs xs z
  | ret {s : X86.State σ} {left : Bytes} {rs : List Signal} :
      s.RIP = stackTop origin → Actual origin s left rs [] ⟨s,left,rs,true⟩
  | wait {s : X86.State σ} {left : Bytes} : GatePC s.RIP →
      Actual origin s left [] [snapshot s] ⟨s,left,[],false⟩
  | park {s : X86.State σ} {left : Bytes} {rs : List Signal} {xs : List Attempt} {z : End σ} :
      GatePC s.RIP → Actual origin s left rs xs z →
      Actual origin s left (.park::rs) (snapshot s::xs) z
  | reply {s t : X86.State σ} {left : Bytes} {rs : List Signal} {xs : List Attempt} {z : End σ}
      {v : Word} : GatePC s.RIP → KernelReply s t v left →
      Actual origin t (left.drop (copied s v)) rs xs z →
      Actual origin s left (.reply v::rs) (snapshot s::xs) z

variable {xs : List Attempt} {z : End σ}

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

omit [PhysicalMemory σ] in
theorem ordinary (h : RegularPC s.RIP) : ¬ GatePC s.RIP :=
  fun hit => hit.elim h.2.2.1 h.2.2.2

omit [PhysicalMemory σ] in
theorem before (h : RegularPC s.RIP) (out : OutsideTransfer x) : s.RIP ≠ x := by
  intro eq
  rw [← eq] at out
  exact out.elim (Nat.not_lt_of_le h.1) (Nat.not_le_of_lt h.2.1)

omit [PhysicalMemory σ] in
theorem apart (gate : GatePC v) (out : OutsideTransfer x) : v ≠ x := by
  intro eq
  subst x
  unfold OutsideTransfer at out
  rcases gate with rfl|rfl <;> revert out <;> decide
end

theorem Actual.run (e : Actual origin s left signals xs z) (outside : OutsideTransfer (stackTop origin))
    (h : Leg s t) : Actual origin t left signals xs z := by
  induction h generalizing xs left signals with
  | nil => exact e
  | cons ip act _ ih =>
    cases e with
    | cpu _ _ same rest => cases deterministic act same; exact ih rest
    | ret eq => exact (before ip outside eq).elim
    | wait gate | park gate | reply gate => exact (ordinary ip gate).elim

theorem Actual.done (e : Actual origin s left signals xs z) (outside : OutsideTransfer (stackTop origin))
    (eq : s.RIP = stackTop origin) : xs = [] ∧ z = ⟨s,left,signals,true⟩ := by
  cases e with
  | cpu _ no => exact (no eq).elim
  | ret => exact ⟨rfl,rfl⟩
  | wait gate | park gate | reply gate => exact (apart gate outside eq).elim

end Binary.Mover

end JobChannel.Broker.Linked
