import Harness.Spec.Channel.HTTPS.Ingress
import Harness.Spec.Channel.Harness.Workspace.Final

set_option autoImplicit false
namespace JobChannel.HTTPS
open _root_.JobChannel.Harness

variable {j : Settings} {reply : Receipts} {s : Book} {raw results read : Bytes}

def planned (cfg : Config) (raw results : Bytes) (dir : Pipe) :=
  stream (expected dir (agent cfg raw results).writes)

theorem visible {cfg : Config} {dir : Pipe}
    (sub : read <+: planned cfg raw results dir) (k : Nat) :
    drain dir k read <+: expected dir (agent cfg raw results).writes := by
  apply drain_prefix _ _ _ _ _ sub
  intro frame h
  obtain ⟨o,hm,fromOutput⟩ := List.mem_filterMap.mp h
  split at fromOutput
  · rename_i he
    cases fromOutput
    rw [← he]
    exact (core_guarantees cfg raw results).2.2 _ hm
  · contradiction

theorem Session.commandsAt (ok : Session j reply s) (incoming : raw <+: supply s.replies)
    (sub : read <+: planned j.cfg raw results .command) (k : Nat) :
    ∃ cs : List Call, cs <+: offered s.replies ∧ drain .command k read = cs.map Call.frame ∧
      (cs.map Call.id).Nodup ∧ ∀ c ∈ cs, Origin j reply s c := by
  have complete := visible sub k
  rw [(Circuit.projected _).1] at complete
  obtain ⟨cs,subcs,eq⟩ := List.prefix_map_iff.mp complete
  have allCalls := subcs.trans (ok.issued incoming results)
  exact ⟨cs,allCalls,eq,ok.offeredOnce.sublist (allCalls.map Call.id).sublist,
    fun _ mem => ok.origin (allCalls.subset mem)⟩

open Workspace in
def CommandSource (j : Settings) (reply : Receipts) (s : Book) (cs : List Call)
    (scenario : Scenario) (pre : List Workspace.Event) (r : Request) (op : Op) : Prop :=
  match r with
  | .setup i _ => ∃ f, scenario.files[i]? = some f ∧ Setup f op
  | .direct i _ =>
    ∃ c a, cs[i]? = some c ∧ Origin j reply s c ∧ Tools.prepare c.frame = some a ∧
      Tools.ValidAction c.frame a ∧ Direct a op
  | .child i _ _ =>
    ∃ c a, cs[i]? = some c ∧ Origin j reply s c ∧ Tools.prepare c.frame = some a ∧
      Tools.ValidAction c.frame a ∧ a.tool = .run ∧
      ∃ launch ∈ pre, launch.request = .direct i ⟨.exec compiler (argv a),true⟩ ∧
        launch.op = some (.exec compiler (argv a)) ∧ launch.target.isSome = true
  | _ => False

private theorem locate {cs : List Call} {i : Nat} {f : Frame}
    (h : (cs.map Call.frame)[i]? = some f) :
    ∃ c ∈ cs, cs[i]? = some c ∧ c.frame = f := by
  rw [List.getElem?_map] at h
  obtain ⟨c,atIndex,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨c,List.mem_of_getElem? atIndex,atIndex,rfl⟩

open Workspace in
theorem attributed {cs : List Call} (origin : ∀ c ∈ cs, Origin j reply s c)
    {scenario : Scenario} {pre : List Workspace.Event} {r : Request} {op : Op}
    (why : Justified scenario (cs.map Call.frame) pre r op) :
    CommandSource j reply s cs scenario pre r op := by
  cases r with
  | setup => exact why
  | direct | child =>
    obtain ⟨f,a,idx,rest⟩ := why
    obtain ⟨c,mem,atIndex,rfl⟩ := locate idx
    exact ⟨c,a,atIndex,origin _ mem,rest⟩
  | start | result => exact why

open Workspace in
structure Local (j : Settings) (reply : Receipts) (s : Book)
    (initial : Initial) (scenario : Scenario) (fs : List Frame) (n : Nat) : Prop where
  verified : Refined initial scenario fs (trace initial scenario fs n)
  occurrences : ∃ cs : List Call, cs <+: offered s.replies ∧ fs = cs.map Call.frame ∧
    (cs.map Call.id).Nodup ∧ (∀ c ∈ cs, Origin j reply s c) ∧
    ∀ pre e post op, trace initial scenario fs n = pre ++ e :: post → e.op = some op →
      CommandSource j reply s cs scenario pre e.request op

open Workspace in
theorem Session.localEffects (ok : Session j reply s) (incoming : raw <+: supply s.replies)
    (sub : read <+: planned j.cfg raw results .command)
    (initial : Initial) (scenario : Scenario) (k n : Nat) :
    Local j reply s initial scenario (drain .command k read) n := by
  obtain ⟨cs,subcs,eq,once,auth⟩ := ok.commandsAt incoming sub k
  refine ⟨prefix_refinement initial List.prefix_rfl n,cs,subcs,eq,once,auth,?_⟩
  intro pre e post op part active
  have subset : drain .command k read <+: cs.map Call.frame := by rw [eq]; exact List.prefix_rfl
  exact attributed auth (effect_origin initial subset n part active)

end JobChannel.HTTPS
