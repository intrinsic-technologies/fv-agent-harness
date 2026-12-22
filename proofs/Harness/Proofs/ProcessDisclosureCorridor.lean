import Harness.Proofs.ProcessDisclosureVisits
import Harness.Proofs.ProcessToolsAccepted

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Away)
open JobChannel.Harness JobChannel.HTTPS.Agent

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k n a j b i t : Nat} {f : Frame}
    {row : Row} {first fork shut close : Event} {es : List Event}

theorem currentBetween (low : a ≤ j) (high : j ≤ b)
    (left : ToolIO.Current r k a i f) (right : ToolIO.Current r k b i f) :
    ToolIO.Current r k j i f := by
  obtain ⟨tail,eq⟩ := ProcessTools.frames_mono r k
    (Nat.sub_le_sub_right (Nat.le_trans low high) k)
  have len := congrArg List.length eq
  rw [List.length_append,left.1,right.1] at len
  have nil : tail = [] := List.length_eq_zero_iff.mp (by omega)
  rw [nil,List.append_nil] at eq
  apply ProcessTools.current_later left
  apply ProcessTools.taken_between low high
  rw [left.2.2,right.2.2,eq]

theorem Window.between (win : Window r k n row first fork shut es close)
    (lo : first.resume ≤ j) (hi : j < close.issue)
    (issue : Transport.entered Harness.Spec.Runtime.large r.state j 1) :
    ∃ e ∈ fork :: shut :: es, e.issue = j := by
  obtain ⟨idx,g,stop,tail,_,calls⟩ := win.visits
  have beginMem : first ∈ first :: fork :: shut :: (es ++ [close]) := .head _
  have endMem : close ∈ first :: fork :: shut :: (es ++ [close]) := by simp
  obtain ⟨⟨low,_,left,_⟩,before,_⟩ := calls.2.1 first (List.mem_append_left tail beginMem)
  obtain ⟨⟨_,high,right,_⟩,after,_⟩ := calls.2.1 close (List.mem_append_left tail endMem)
  have earlier := before.order
  have later := after.order
  have here := currentBetween (j := j) (by omega) (by omega) left right
  obtain ⟨e,mem,eq⟩ := calls.2.2 j ⟨by omega,by omega,here,issue⟩
  rcases List.mem_append.mp mem with pre | rest
  · rcases List.mem_cons.mp pre with firstEq | more
    · subst e
      omega
    rcases List.mem_cons.mp more with forkEq | more
    · subst e
      exact ⟨fork,.head _,eq⟩
    rcases List.mem_cons.mp more with shutEq | more
    · subst e
      exact ⟨shut,.tail _ (.head _),eq⟩
    rcases List.mem_append.mp more with inner | last
    · exact ⟨e,.tail _ (.tail _ inner),eq⟩
    · have := List.mem_singleton.mp last
      subst e
      omega
  · have := (List.pairwise_append.mp calls.1).2.2 close endMem e rest
    omega

theorem Window.parent (win : Window r k n row first fork shut es close)
    (lo : first.resume ≤ j) (hi : j < close.issue)
    (issue : Transport.entered Harness.Spec.Runtime.large r.state j 1) :
    let number := (r.state j).cpu.GPR[0].toNat
    number = 22 ∨ number = 5 ∨ number = 30 ∨
      ∃ e ∈ es, e.issue = j ∧ Reading r e := by
  obtain ⟨e,mem,rfl⟩ := win.between lo hi issue
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inl win.forked.1.1
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inr (.inl win.shutNr)
  rcases win.pump e mem with read | poll
  · exact .inr (.inr (.inr ⟨e,mem,rfl,read⟩))
  · exact .inr (.inr (.inl poll))

theorem Window.allowed (win : Window r k n row first fork shut es close)
    (lo : first.resume ≤ j) (hi : j < close.issue)
    (issue : Transport.entered Harness.Spec.Runtime.large r.state j 1) :
    let number := (r.state j).cpu.GPR[0].toNat
    number = 22 ∨ number = 5 ∨ number = 30 ∨ number = 0 := by
  rcases win.parent lo hi issue with h | h | h | ⟨e,_,rfl,read,_,_⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr read))

end Harness.Proofs.ProcessDisclosure.Capture
