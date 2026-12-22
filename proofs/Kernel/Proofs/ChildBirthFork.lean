import Kernel.Proofs.ChildBirthHistory
import Kernel.Proofs.FamilyForkTameOrder

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.NetRun (pidCounter pidOf PidHistory)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c q : Fin 16}
    {j k : Nat} {b : PlatformState}

private theorem otherBound (hw : valid w) (ne : q ≠ c)
    (entry : PidHistory (traceWith e sig b) j)
    (path : Span e sig (SuccessTameTick w e sig b p c (pidCounter (traceWith e sig b j)))
      j (traceWith e sig b j) k (traceWith e sig b k)) :
    ∀ i, j ≤ i → i ≤ k → Transport.live lm (traceWith e sig b i) q →
      pidOf (traceWith e sig b i) q < pidCounter (traceWith e sig b j) := by
  let s := traceWith e sig b
  refine (path.fold (fun t x => s t = x ∧ j ≤ t ∧
    ∀ i, j ≤ i → i ≤ t → Transport.live lm (s i) q → pidOf (s i) q < pidCounter (s j))
    ⟨rfl,Nat.le_refl _,?_⟩ ?_).2.2
  · intro i lo hi
    obtain rfl := Nat.le_antisymm hi lo
    exact entry.bound q
  rintro t x y obs ⟨eq,le,past⟩ edge tick
  subst x
  have dst : s (t+1) = y := (next_trace (b₀ := b) (sig := sig) (k := t) edge).1
  refine ⟨dst,Nat.le.step le,?_⟩
  intro i lo hi alive
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · rw [dst] at alive ⊢
    obtain ⟨st,num,_⟩ := tick.otherWords hw ne
    have kept : FieldEq (s t) y q lm.procStateOff :=
      UInt32.toBitVec_inj.mp ((field_load y q (off := 688) (by decide)).symm.trans
        (st.trans (field_load (s t) q (off := 688) (by decide))))
    rw [← ChildBirth.pidNat y q,num,ChildBirth.pidNat]
    exact past t le (Nat.le_refl _) (live_before kept alive)
  exact past i lo (Nat.le_of_lt_succ lt) alive

theorem SuccessTameTick.occupiedStep
    (h : SuccessTameTick w e sig b p c (pidCounter (traceWith e sig b j)) k
      (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hw : valid w) (entry : PidHistory (traceWith e sig b) j)
    (path : Span e sig (SuccessTameTick w e sig b p c (pidCounter (traceWith e sig b j)))
      j (traceWith e sig b j) k (traceWith e sig b k)) :
    ChildBirth.Step (traceWith e sig b) k := by
  intro v occ
  by_cases eq : v = c
  · subst v
    rcases h.order occ with ⟨st,id,_⟩ | ⟨_,num,_,_⟩
    · exact .inl ⟨fun free => occ (st.trans free),id⟩
    right
    intro i hi seen q ne alive
    rw [← ChildBirth.pidNat _ c,num]
    rcases Nat.le_total i j with pre | post
    · exact entry.past i pre seen q alive
    exact otherBound hw ne entry path i post hi alive
  obtain ⟨st,id,_⟩ := h.otherWords hw eq
  exact .inl ⟨fun free => occ (st.trans free),id⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
