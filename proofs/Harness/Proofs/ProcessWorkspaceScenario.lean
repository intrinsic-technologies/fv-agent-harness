import Harness.Proofs.ProcessWorkspaceOrder

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace Harness.Proofs.ProcessWorkspace
open Harness.Spec.Headline Harness.Spec.Headline.ToolIO
open Harness.Proofs.ProcessToolFiles
open JobChannel.HTTPS.Agent JobChannel.Harness
open Workspace (Request Choices Scenario)

variable {r : KernelRun} {k n i : Nat}

private def selected (c : Choices) : Choices :=
  { c with output := [], outcomes := [.returned 5], children := [] }

private theorem invoke_selected (a : Tools.Action) (c : Choices) :
    Workspace.invoke a (selected c) = Workspace.invoke a c := by
  unfold Workspace.invoke
  cases a.tool <;> rfl

private theorem completed (f : Frame) (c : Choices) :
    (send (Workspace.reply f (selected c)) (selected c).outcomes).status = .complete := by
  have body : (Workspace.reply f (selected c)).body = [] := by
    unfold Workspace.reply
    have fits : (selected c).output.length ≤ resultMax ∧ text (selected c).output = true := by
      change ([] : List UInt8).length ≤ resultMax ∧ text [] = true
      decide
    rw [ite_eq_left fits]
    rfl
  generalize Workspace.reply f (selected c) = g at body ⊢
  cases g with
  | mk tag bs =>
    change bs = [] at body
    subst bs
    rfl

private theorem keep_tag (tag : Workspace.Attempt → Request)
    (ok : ∀ a, ModelCall (tag a) = true) (xs : List Workspace.Attempt) :
    (xs.map tag).filter ModelCall = xs.map tag := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.filter_cons_of_pos (ok x),ih]

private theorem keep_startup (s : Scenario) :
    (Workspace.startup s).filter ModelCall = Workspace.startup s := by
  unfold Workspace.startup
  generalize s.files.zipIdx = fs
  induction fs with
  | nil => rfl
  | cons pair fs ih =>
    rw [List.flatMap_cons,List.filter_append,ih,keep_tag (Request.setup pair.2) (fun _ => rfl)]

private theorem keep_block (i : Nat) (f : Frame) (c : Choices) :
    (Workspace.block i f (selected c)).filter ModelCall =
      match Tools.prepare f with
      | none => []
      | some a => (Workspace.invoke a c).map (Request.direct i) := by
  cases h : Tools.prepare f with
  | none => simp [Workspace.block,Workspace.effects,h,ModelCall]
  | some a =>
    have empty : (selected c).children = [] := rfl
    have direct := keep_tag (Request.direct i) (fun _ => rfl)
    simp [Workspace.block,Workspace.effects,h,empty,invoke_selected,ModelCall,direct]

private def AtBlock (r : KernelRun) (k n i : Nat) (c : Choices) : Prop :=
  ∀ f, (frames r k n)[i]? = some f →
    Matches r k (k+n) (i+1 < (frames r k n).length) (rows r k n (i+1))
      ((Workspace.block i f (selected c)).filter ModelCall)

private theorem choose_block (rejected : Rejected r k n) (cmd : ∀ t, Command r k n t)
    (i : Nat) : ∃ c, AtBlock r k n i c := by
  cases frame : (frames r k n)[i]? with
  | none =>
    refine ⟨{},?_⟩
    intro f hit
    rw [frame] at hit
    contradiction
  | some f =>
    cases prepared : Tools.prepare f with
    | none =>
      refine ⟨{},?_⟩
      intro g hit
      have eq : f = g := Option.some.inj (frame.symm.trans hit)
      subst g
      rw [keep_block,prepared,rejected i f frame prepared]
      exact .nil fun _ => rfl
    | some a =>
      obtain ⟨c,yes⟩ := cmd a.tool i f a frame prepared rfl
      refine ⟨c,?_⟩
      intro g hit
      have eq : f = g := Option.some.inj (frame.symm.trans hit)
      subst g
      rw [keep_block,prepared]
      exact yes

private theorem follow (setup : Nat → Choices) (c : Nat → Choices)
    (blocks : ∀ i, AtBlock r k n i (c i)) (fs : List Frame)
    (size : (frames r k n).length = i + fs.length)
    (found : ∀ d f, fs[d]? = some f → (frames r k n)[i+d]? = some f) :
    Matches r k (k+n) False (remaining r k n (i+1))
      ((Workspace.loop { files := files, setup := setup, command := fun j => selected (c j) }
        i fs).filter ModelCall) := by
  induction fs generalizing i with
  | nil =>
    have past : (frames r k n).length < i+1 := by simp at size; omega
    rw [remaining_nil past]
    exact .nil False.elim
  | cons f fs ih =>
    have head := blocks i f (found 0 f rfl)
    rw [Workspace.loop]
    simp only [completed,eq_self,ite_true,List.filter_append]
    rw [remaining_split]
    simp only [List.length_cons] at size
    by_cases done : i+1 < (frames r k n).length
    · apply head.append done
      apply ih (i := i+1) (by omega)
      intro d g hit
      rw [show i+1+d = i+(d+1) by omega]
      exact found (d+1) g hit
    · have empty : fs = [] := List.length_eq_zero_iff.mp (by omega)
      subst fs
      have past : (frames r k n).length < i+1+1 := by simp at size; omega
      rw [remaining_nil past,List.append_nil,Workspace.loop,List.filter_nil,List.append_nil]
      exact head.weaken

theorem scenario (startup : Startup r k n) (rejected : Rejected r k n)
    (listing : Command r k n .listDir) (read : Command r k n .readFile)
    (write : Command r k n .writeFile) (stat : Command r k n .stat)
    (chmod : Command r k n .chmod) (rename : Command r k n .rename)
    (run : Command r k n .run) : ScenarioAt r k n := by
  have cmd : ∀ t, Command r k n t := by
    intro t
    cases t <;> assumption
  obtain ⟨setup,start,installed⟩ := startup
  let c := fun i => Classical.choose (choose_block rejected cmd i)
  have blocks : ∀ i, AtBlock r k n i (c i) := fun i => Classical.choose_spec (choose_block rejected cmd i)
  let s : Scenario := { files := files, setup := setup, command := fun j => selected (c j) }
  have joined : Matches r k (k+n) False (fileCalls r k n)
      ((Workspace.program s (frames r k n)).filter ModelCall) := by
    rw [← remaining_zero,remaining_split,Workspace.program,List.filter_append,keep_startup]
    by_cases nonempty : frames r k n ≠ []
    · rw [ite_eq_left (installed nonempty)]
      apply start.append nonempty
      apply follow setup c blocks
      · simp
      · intro d f hit
        simpa using hit
    · have empty := Classical.not_not.mp nonempty
      have past : (frames r k n).length < 1 := by simp [empty]
      rw [remaining_nil past,List.append_nil,empty,Workspace.loop]
      simp only [ite_self,List.filter_nil,List.append_nil]
      exact start.weaken
  refine ⟨s,rfl,?_⟩
  intro idx j p hit
  obtain ⟨q,model,a,attempt,issued,opened,reported⟩ := joined.lookup hit
  exact ⟨q,a,model,attempt,issued,opened,reported⟩

end Harness.Proofs.ProcessWorkspace
