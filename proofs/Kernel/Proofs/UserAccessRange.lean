import Kernel.Proofs.UserAccessByte

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem rangeError {α β : Type} (g : Nat → α)
    (f : α → β → Walk.Action (ForInStep β)) (bs : Nat → β) (ss : Nat → BusCpu)
    (m j k : Nat) (e : Fault) (lo : j ≤ k) (hi : k < j + m)
    (ok : ∀ i, j ≤ i → i < k →
      (f (g i) (bs i)).run (ss i) = (.ok (.yield (bs (i + 1))), ss (i + 1)))
    (fail : (f (g k) (bs k)).run (ss k) = (.error e, ss (k+1))) :
    (forIn ((List.range' j m).map g) (bs j) f).run (ss j) = (.error e,ss (k+1)) := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    simp only [List.range'_succ, List.map_cons, List.forIn_cons]
    rcases Nat.eq_or_lt_of_le lo with rfl | lt
    · exact specM_bind_run_error _ _ fail
    rw [specM_bind_run _ _ (ok j (Nat.le_refl _) lt)]
    exact ih (j+1) lt (by omega) (fun i low high => ok i (by omega) high)

variable [inst : Bindings] {i : Fin 16} {s : BusCpu}

def ByteAt (i : Fin 16) (s : BusCpu) (n : Nat) (ip : Addr) (j : Nat) (r : ByteResult) : Prop :=
  ∀ z, UserInstr.Prefix.Variant i s z → Stages z (n+j) (ip + BitVec.ofNat 64 j) r

def PrefixOK (i : Fin 16) (s : BusCpu) (n : Nat) (ip : Addr)
    (b : Nat → BitVec 8) (p : Nat → Address_Translation) (count : Nat) : Prop :=
  ∀ j, j < count → ByteAt i s n ip j (.ok (b j,p j))

theorem fetchPrefix (h : UserState.Hardware inst i s) (cs : UserInstr.CodeOK s s)
    (holes : Holes s.external.ram) (backed : UserRun.SlotBacked s.external.ram i)
    (n : Nat) (ip : Addr) (count : Nat) :
    ∃ b p, PrefixOK i s n ip b p count ∨
      ∃ j e, j < count ∧ PrefixOK i s n ip b p j ∧ ByteAt i s n ip j (.error e) := by
  induction count with
  | zero =>
    exact ⟨fun _ => 0,fun _ => (logicalAddressFromOracle s.oracle s.CS s.CPL ip).1,
      .inl (fun j lt => by omega)⟩
  | succ count ih =>
    obtain ⟨b,p,ok | ⟨j,e,lt,ok,fail⟩⟩ := ih
    · obtain ⟨r,run⟩ := stages h cs holes backed (n+count) (ip + BitVec.ofNat 64 count)
      cases r with
      | error e => exact ⟨b,p,.inr ⟨count,e,by omega,ok,run⟩⟩
      | ok pair =>
        obtain ⟨x,t⟩ := pair
        refine ⟨fun j => if j = count then x else b j,
          fun j => if j = count then t else p j,.inl ?_⟩
        intro j lt
        by_cases eq : j = count
        · subst j
          simpa only [ByteAt,↓reduceIte] using run
        · simpa only [eq,↓reduceIte] using ok j (by omega)
    · exact ⟨b,p,.inr ⟨j,e,by omega,ok,fail⟩⟩

end Kernel.Proofs.Direct.UserAccess
