import Kernel.Proofs.FlowCertNotice

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Proofs.Checked.Ena NicAdmin
open scoped Service
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {h : Nat}

theorem Notice.queue (x : Notice h s t) (tx : Bool) (q : IoQueue) :
    Notice h s (withQueue t tx q) := by
  cases tx <;> exact ⟨x.frame,x.log,x.tx,x.produced,x.link,x.credits,x.pending⟩

def Notice.Result (h : Nat) (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : Kernel.Proofs.Checked.Ena.Step cfg m × Nat) := Notice h s v.1

theorem Notice.result (x : Notice h s t) (n : Nat) : Notice.Result h s (t,n) := x

theorem Notice.choose {p : Prop} [Decidable p] {a b : Kernel.Proofs.Checked.Ena.Step cfg m × Nat}
    (x : Notice.Result h s a) (y : Notice.Result h s b) :
    Notice.Result h s (if p then a else b) := by
  split <;> assumption

theorem Notice.words (x : Notice h s t) (ws : List Nat) (short : ws.length ≤ 14) :
    Notice h s (putWords t (slot h + 8) ws) := by
  apply List.foldlRecOn (motive := Notice h s) _ _ x
  rintro y prev ⟨v,j⟩ mem
  have bound : j < ws.length + 0 := List.snd_lt_of_mem_zipIdx mem
  exact prev.field v (by omega) (by omega)

theorem Notice.cq (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) (h : Nat) :
    Notice.Result h s (createCq s cmd (slot h)) := by
  simp only [createCq,Id.run,pure,bind]
  repeat' first
    | with_reducible apply Notice.result
    | with_reducible apply Notice.field
    | with_reducible apply Notice.queue
    | exact ⟨.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | split
    | omega

theorem Notice.sq (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) (h : Nat) :
    Notice.Result h s (createSq s cmd (slot h)) := by
  simp only [createSq,Id.run,pure]
  repeat' first
    | with_reducible apply Notice.result
    | with_reducible apply Notice.field
    | with_reducible apply Notice.queue
    | exact ⟨.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | split
    | omega

private theorem Notice.destroySqResult (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) (h : Nat) :
    Notice.Result h s (destroySq s cmd) := by
  simp only [destroySq,Id.run,pure]
  repeat' first
    | with_reducible apply Notice.result
    | with_reducible apply Notice.queue
    | exact ⟨.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | split

private theorem Notice.destroyCqResult (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) (h : Nat) :
    Notice.Result h s (destroyCq s cmd) := by
  simp only [destroyCq,Id.run,pure]
  repeat' first
    | with_reducible apply Notice.result
    | with_reducible apply Notice.queue
    | exact ⟨.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | split

set_option maxHeartbeats 1200000 in
theorem Notice.operation (s : Kernel.Proofs.Checked.Ena.Step cfg m) (cmd : ByteArray) (h : Nat) :
    Notice h s (adminCommand s cmd (slot h)).1 := by
  change Notice.Result h s (adminCommand s cmd (slot h))
  have mac : cfg.mac.toBytes.size = 6 := rfl
  simp only [adminCommand]
  split
  · exact Notice.sq s cmd h
  · exact Notice.destroySqResult s cmd h
  · exact Notice.cq s cmd h
  · exact Notice.destroyCqResult s cmd h
  all_goals
    repeat' first
      | with_reducible apply Notice.choose
      | with_reducible apply Notice.result
      | with_reducible exact Notice.refl _ _
      | with_reducible apply Notice.field
      | with_reducible apply Notice.bytes
      | with_reducible apply Notice.words
      | split
      | exact ⟨.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩
      | decide
      | simp only [List.length_cons,List.length_nil]
      | omega

end Kernel.Proofs.Direct.FlowCert
