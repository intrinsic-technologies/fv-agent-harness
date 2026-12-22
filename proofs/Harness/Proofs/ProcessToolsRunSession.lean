import Harness.Proofs.ProcessToolsGuardSession
import Harness.Proofs.ProcessToolsTemplate

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Kernel.Spec.Guarantees.ProcessView (Call nr)
open ProcessResults (Live Entry Past Request Resume Output)

abbrev RunCondition := KernelRun → Nat → Nat → Nat → Frame → Tools.Action →
  CPU → List ResultIO.Event → Nat → CPU → Prop

structure RunSession (P : RunCondition) (r : KernelRun) (k n i : Nat) (f : Frame)
    (a : Tools.Action) (origin : CPU) (live : Live) : Prop where
  past : ∀ {es j s}, live es j s → Past r k j i f es
  accepted : ∀ {es j s}, live es j s → ToolIO.Accepted r k j i f a
  bound : ∀ {es j s}, live es j s → j ≤ k+n
  active : ∀ {es j s}, live es j s → Active r j 1 s
  route : ∀ {es j s t}, live es j s → Path OffGate s t → ∃ l, j ≤ l ∧ live es l t
  resume : ∀ {es j s pc}, live es j s → Request s pc →
    (∀ h, j ≤ h → h < k+n → live es h s → Call large r.state 1 h →
      SafeRequest r h a ∧ P r k n i f a origin es h s) →
    ∃ e t, j ≤ e.issue ∧ live es e.issue s ∧
      Resume r k n e s t pc ∧ live (es ++ [e]) e.resume t

def RunBody (P : RunCondition) (r : KernelRun) (k n : Nat) : Prop :=
  ∀ {i f a live j s}, RunSession P r k n i f a s live → a.tool = .run →
    live [] j s → Entry s f a → ArgvWords s.external →
    ∃ es l t result, j ≤ l ∧ live es l t ∧ Output s t result

def RunRank (r : KernelRun) (k n h : Nat) : Prop :=
  ∃ i f a, (ToolIO.frames r k (h-k)).length = i+1 ∧
    (ToolIO.frames r k n)[i]? = some f ∧ Tools.prepare f = some a ∧ a.tool = .run

structure RunRecord (P : RunCondition) (r : KernelRun) (k n i : Nat) (f : Frame)
    (a : Tools.Action) (origin : CPU) (es : List ResultIO.Event) (h : Nat) (s : CPU) : Prop where
  run : a.tool = .run
  entry : Entry origin f a
  argv : ArgvWords origin.external
  start : ∃ j, j ≤ h ∧ Active r j 1 origin ∧ Past r k j i f [] ∧ ToolIO.Accepted r k j i f a
  active : Active r h 1 s
  past : Past r k h i f es
  accepted : ToolIO.Accepted r k h i f a
  issue : Issued r 1 h s
  facts : P r k n i f a origin es h s

def RunProof (P : RunCondition) (r : KernelRun) (k n : Nat) : Prop :=
  ∀ h, k ≤ h → h < k+n → Call large r.state 1 h →
    (nr r.state h ∈ [22,27] ∨ ToolIO.FileNumber (r.state h) 1 ∧ RunRank r k n h) →
    ∃ i f a origin es s, RunRecord P r k n i f a origin es h s

variable {P : RunCondition} {r : KernelRun} {k n i j h : Nat}
  {f : Frame} {a : Tools.Action} {origin s : CPU} {es : List ResultIO.Event}

theorem RunProof.atRank (proof : RunProof P r k n) (lo : k ≤ h) (hi : h < k+n)
    (call : Call large r.state 1 h) (file : ToolIO.FileNumber (r.state h) 1)
    (rank : (ToolIO.frames r k (h-k)).length = i+1)
    (seen : (ToolIO.frames r k n)[i]? = some f) (parsed : Tools.prepare f = some a)
    (tool : a.tool = .run) :
    ∃ origin es s, RunRecord P r k n i f a origin es h s := by
  obtain ⟨u,g,b,origin,es,s,hit⟩ :=
    proof h lo hi call (.inr ⟨file,i,f,a,rank,seen,parsed,tool⟩)
  have current := hit.past.current
  have same : i = u := Nat.succ.inj (rank.symm.trans current.1)
  subst u
  obtain ⟨tail,eq⟩ := frames_mono r k (show h-k ≤ n by omega)
  have within : i < (ToolIO.frames r k (h-k)).length := by omega
  rw [← eq,List.getElem?_append_left within] at seen
  have frame : f = g := Option.some.inj (seen.symm.trans current.2.1)
  subst g
  have action : a = b := Option.some.inj (parsed.symm.trans hit.entry.prepared)
  subst b
  exact ⟨origin,es,s,hit⟩

end JobChannel.HTTPS.Agent.ProcessTools
