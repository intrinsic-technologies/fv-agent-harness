import Harness.Spec.Channel.Harness.Prefixes

set_option autoImplicit false
namespace JobChannel.Harness.Circuit
open Traffic

structure Schedule where
  replies : List Attempt
  results : List Attempt
  requests : List Attempt
  commands : List Attempt
  returns : List Outcome

def commandsOf (os : List Output) := os.filterMap fun o => match o with
  | .command c => some c
  | _ => none

theorem projected (os : List Output) :
    expected .command os = (commandsOf os).map Call.frame ∧
    writtenIds os = (commandsOf os).map Call.id := by
  induction os with
  | nil => exact ⟨rfl,rfl⟩
  | cons o os ih =>
    cases o <;> simp [expected,commandsOf,writtenIds,Output.pipe,Output.frame] at ih ⊢ <;> exact ih

theorem listed {c : Call} {os : List Output} (h : c ∈ commandsOf os) :
    Output.command c ∈ os := by
  obtain ⟨o,inList,eq⟩ := List.mem_filterMap.mp h
  cases o with
  | request => contradiction
  | command a =>
    change some a = some c at eq
    cases eq
    exact inList

end JobChannel.Harness.Circuit
