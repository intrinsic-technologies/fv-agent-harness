import Kernel.Proofs.RunGuardPhysicalTeardownPhase
import Kernel.Proofs.RunGuardPhysicalTeardownWedgeAdmin

namespace Kernel.Proofs.Direct.RunGuardPhysicalTeardown
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open EgressRun RunService
open scoped Service
open Service.Shadow (Upon)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {p n : Nat}

structure FetchSafe (p n : Nat) (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  head : 11 ≤ s.nic.adminHead
  phase : Phase False s.nic p n

namespace FetchSafe

theorem same (ok : FetchSafe p n s) (head : 11 ≤ t.nic.adminHead)
    (held : DmaRun.TxHeld s.nic t.nic)
    (enabled : t.nic.ctrl.txSqDestroyed = s.nic.ctrl.txSqDestroyed) :
    FetchSafe p n t :=
  ⟨head,ok.phase.prepare held fun ready _ => .inr ⟨enabled.trans ready.enabled,False.elim⟩⟩

theorem ctrl (ok : FetchSafe p n s) (v : ControllerState)
    (count : v.txCompleted = s.nic.ctrl.txCompleted)
    (tail : v.txTail = s.nic.ctrl.txTail)
    (pending : v.txPending = s.nic.ctrl.txPending)
    (enabled : v.txSqDestroyed = s.nic.ctrl.txSqDestroyed) :
    FetchSafe p n (withCtrl s v) :=
  ok.same ok.head ⟨pending,count,fun _ h => ⟨tail.symm.trans h,rfl⟩⟩ enabled

theorem field (ok : FetchSafe p n s) (a len v : Nat) :
    FetchSafe p n (putField s a len v) := by
  constructor
  · rw [RunService.field_nic]
    exact ok.head
  · rw [RunService.field_nic]
    exact ok.phase

theorem choose {r : Prop} [Decidable r] {a b : Kernel.Proofs.Checked.Ena.Step cfg m × Nat}
    (x : FetchSafe p n a.1) (y : FetchSafe p n b.1) :
    FetchSafe p n (if r then a else b).1 := by split <;> assumption

theorem drop (ok : FetchSafe p n s) (head : 11 ≤ t.nic.adminHead)
    (tail : t.nic.ctrl.txTail = none) (pending : t.nic.ctrl.txPending = s.nic.ctrl.txPending)
    (count : t.nic.ctrl.txCompleted = s.nic.ctrl.txCompleted) :
    FetchSafe p n t := by
  refine ⟨head,ok.phase.prepare ⟨pending,count,?_⟩ (fun _ _ => .inl tail)⟩
  intro _ live
  rw [tail] at live
  contradiction

end FetchSafe

private theorem no_tail (ok : FetchSafe p n s) {q : IoQueue} (tx : s.nic.tx = some q)
    (absent : ¬ q.sqBase.isSome = true) : s.nic.ctrl.txTail = none := by
  rcases ok.phase with ⟨ready,_,_⟩ | done
  · obtain ⟨r,eq,base,_⟩ := ready.queue
    rw [Option.some.inj (tx.symm.trans eq),base] at absent
    exact absurd rfl absent
  · exact done.1

private theorem new_sq (ok : FetchSafe p n s) (cmd : ByteArray) (out : Nat) :
    FetchSafe p n (createSq s cmd out).1 := by
  cases tx : (field cmd 4 1 == 0x20) <;>
    simp only [createSq,Id.run,pure,tx,queue,Bool.false_eq_true,ite_false,ite_true]
  · repeat' first
      | with_reducible exact ok
      | with_reducible apply FetchSafe.field
      | exact ⟨ok.head,ok.phase.view rfl⟩
      | split
  split
  · exact ok
  split
  · exact ok
  split
  · rename_i q eq
    split
    · exact ok
    split
    · exact ok
    rename_i absent
    split
    · exact ok
    · apply FetchSafe.field
      apply FetchSafe.field
      exact ok.drop ok.head (no_tail (s := s) ok eq absent) rfl rfl
  · exact ok

private theorem new_cq (ok : FetchSafe p n s) (cmd : ByteArray) (out : Nat) :
    FetchSafe p n (createCq s cmd out).1 := by
  cases tx : (field cmd 5 1 == 2) <;>
    simp only [createCq,Id.run,pure,bind,tx,queue,Bool.false_eq_true,ite_false,ite_true]
  all_goals
    repeat' first
      | with_reducible exact ok
      | with_reducible apply FetchSafe.field
      | exact ⟨ok.head,ok.phase.view rfl⟩
      | split
  rename_i absent free
  have tail : s.nic.ctrl.txTail = none := by
    rcases ok.phase with ⟨ready,_,_⟩ | done
    · obtain ⟨q,eq,_⟩ := ready.queue
      simp [eq] at absent
    · exact done.1
  have empty : s.nic.ctrl.txPending = [] := by simpa using free
  exact ⟨ok.head,.inr ⟨tail,.inl empty⟩⟩

private theorem remove_sq (ok : FetchSafe p n s) (cmd : ByteArray) :
    FetchSafe p n (destroySq s cmd).1 := by
  cases tx : (field cmd 6 1 / 32 == 1) <;>
    simp only [destroySq,Id.run,pure,tx,Bool.false_eq_true,ite_false,ite_true]
  all_goals
    repeat' first
      | exact ok
      | exact ⟨ok.head,ok.phase.view rfl⟩
      | exact ok.drop ok.head rfl rfl rfl
      | split

private theorem remove_cq (ok : FetchSafe p n s) (cmd : ByteArray) :
    FetchSafe p n (destroyCq s cmd).1 := by
  simp only [destroyCq,Id.run,pure]
  split
  · rename_i q eq
    split
    · split
      · exact ok.drop ok.head rfl rfl rfl
      · rename_i absent
        exact ok.drop ok.head (no_tail (s := s) ok eq absent) rfl rfl
    · repeat' first | exact ⟨ok.head,ok.phase.view rfl⟩ | split
  · repeat' first | exact ⟨ok.head,ok.phase.view rfl⟩ | split

namespace FetchSafe

private theorem words (ok : FetchSafe p n s) (a : Nat) (ws : List Nat) :
    FetchSafe p n (putWords s a ws) := by
  unfold putWords
  apply List.foldlRecOn (motive := FetchSafe p n) _ _ ok
  exact fun _ h _ _ => h.field _ _ _

private theorem bytes (ok : FetchSafe p n s) (a : Nat) (b : ByteArray) :
    FetchSafe p n (putBytes s a b) := by
  constructor
  · rw [RunService.bytes_nic]
    exact ok.head
  · rw [RunService.bytes_nic]
    exact ok.phase

theorem operation (ok : FetchSafe p n s) (cmd : ByteArray) (out : Nat) :
    FetchSafe p n (adminCommand s cmd out).1 := by
  simp only [adminCommand]
  split
  · exact new_sq ok cmd out
  · exact remove_sq ok cmd
  · exact new_cq ok cmd out
  · exact remove_cq ok cmd
  all_goals
    repeat' first
      | with_reducible exact ok
      | with_reducible apply FetchSafe.field
      | with_reducible apply bytes
      | with_reducible apply words
      | with_reducible exact ok.ctrl _ rfl rfl rfl rfl
      | split

theorem branch {q : Prop} [Decidable q] (a : FetchSafe p n s) (b : FetchSafe p n t) :
    FetchSafe p n (if q then s else t) := by split <;> assumption

theorem advance (ok : FetchSafe p n s) (i : Nat) (le : 11 ≤ i) :
    FetchSafe p n {s with nic := {s.nic with adminHead := i}} :=
  ok.same le ⟨rfl,rfl,fun _ e => ⟨e,rfl⟩⟩ rfl

theorem one (ok : FetchSafe p n s) (input : Ena.Input) (aq acq depth cd : Nat) :
    Upon (FetchSafe p n) (adminOne input aq acq depth cd s) := by
  simp only [adminOne]
  apply Upon.checked
  intro _
  apply Upon.input
  intro cmd _
  let out := ringEntry acq cd 64 s.nic.adminHead
  have first := ok.field (out+4) 60 0
  have action := choose (r := (input.adminError != 0 || decide (s.nic.adminHead ≥ 11) &&
      (input.badCommandId || input.badAdminFlags || input.badAdminPhase ||
        input.adminExtended.toNat != 0)) = true)
    (a := (putField s (out+4) 60 0,input.adminError.toNat)) first (first.operation cmd out)
  apply Upon.some
  refine advance ?_ _ (Nat.le.step ok.head)
  repeat' first
    | with_reducible exact action
    | with_reducible apply branch
    | with_reducible apply FetchSafe.field
    | with_reducible exact action.ctrl _ rfl rfl rfl rfl

theorem notify (ok : FetchSafe p n s) (i : Ena.Input) (tail : Nat) :
    FetchSafe p n (adminNotify i s tail) := by
  simp only [adminNotify,Id.run,pure]
  repeat' first
    | with_reducible exact ok
    | with_reducible exact Upon.loop (P := FetchSafe p n) (fun _ ht => ht.one i _ _ _ _) ok _
    | split

end FetchSafe

end Kernel.Proofs.Direct.RunGuardPhysicalTeardown
