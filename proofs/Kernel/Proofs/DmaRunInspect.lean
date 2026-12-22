import Kernel.Proofs.ServiceOpen

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
openEnaReplay
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {cfg : Config} {m : Ram} {d : Device} {q : IoQueue}

private theorem passed {α : Type} {p : Prop} [Decidable p]
    {k : Unit → Option α} {x : α} (h : ((guard p : Option Unit) >>= k) = some x) :
    p ∧ k () = some x := by
  by_cases good : p
  · exact ⟨good,by simpa [guard,good] using h⟩
  · simp [guard,good] at h
    cases h

private theorem pass {α : Type} {p : Prop} [Decidable p]
    {k : Unit → Option α} {x : α} (hp : p) (h : k () = some x) :
    ((guard p : Option Unit) >>= k) = some x := by
  simp [guard,hp,h]

theorem readTx_of_checked {v : Nat × ByteArray} (hit : readTx cfg d m q = some v) :
    Physical.readTx cfg d m q = some v := by
  dsimp only [readTx,Physical.readTx] at hit ⊢
  obtain ⟨base,sq,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨rings,hit⟩ := passed hit
  obtain ⟨desc,wire,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨valid,hit⟩ := passed hit
  refine Option.bind_eq_some_iff.mpr ⟨base,sq,pass ?_ ?_⟩
  · simp only [ringValid,Bool.and_eq_true] at rings
    simp only [Bool.and_eq_true]
    exact ⟨by simpa only [ringShape,Bool.and_eq_true] using rings.1.1,
      by simpa only [ringShape,Bool.and_eq_true] using rings.2.1⟩
  refine Option.bind_eq_some_iff.mpr ⟨desc,wire,pass ?_ hit⟩
  simp only [Bool.and_eq_true] at valid ⊢
  exact valid.1

theorem owedTx_eq (ok : d.checkedOwedTx cfg m ≠ .invalid) :
    d.owedTx cfg m = d.checkedOwedTx cfg m := by
  cases tail : d.ctrl.txTail with
  | none =>
    simp only [Kernel.Spec.Ena.Device.owedTx,Device.checkedOwedTx,tail]
    rcases d.ctrl.txPending with _ | ⟨_,_ | _⟩ <;> rfl
  | some t =>
    cases tx : d.tx with
    | none => simp only [Kernel.Spec.Ena.Device.owedTx,Device.checkedOwedTx,tail,tx]
    | some q =>
      cases adv : advance q.head t q.depth with
      | none => simp only [Kernel.Spec.Ena.Device.owedTx,Device.checkedOwedTx,tail,tx,adv]
      | some n =>
        cases hit : readTx cfg d m q with
        | some v =>
          simp only [Kernel.Spec.Ena.Device.owedTx,Device.checkedOwedTx,tail,tx,adv,hit,
            readTx_of_checked hit]
          rcases d.ctrl.txPending with _ | ⟨_,_ | _⟩ <;> rfl
        | none =>
          by_cases zero : n = 0
          · simp [Kernel.Spec.Ena.Device.owedTx,Device.checkedOwedTx,tail,tx,adv,zero]
            rcases d.ctrl.txPending with _ | ⟨_,_ | _⟩ <;> rfl
          · exfalso
            apply ok
            simp [Device.checkedOwedTx,tail,tx,adv,zero,hit]

end Kernel.Proofs.Direct.DmaRun
