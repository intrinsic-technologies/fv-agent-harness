import Harness.Proofs.ServiceDecodeItemSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
open _root_.JobChannel.Harness Fields
variable {tab : Table} {tree : Nat → Provider.Value} {i j k n stop : Nat}
  {f g : Index} {ms : List Member} {m : Member} {bs : Bytes}
  {name : String} {items out : List Item} {seen seen' : List Bytes}
  {vs : List Provider.Value}

structure Projected (vs : List Provider.Value) (items out : List Item) : Prop where
  final : ∃ seen, Acc out seen
  opaqueItems : vs.all opaqueReasoning = true
  groups : ∃ gs, vs.mapM Provider.projectItem = some gs ∧ out = items ++ gs.flatten

theorem Projected.cons {v : Provider.Value} {mid : List Item}
    (hd : Contributes v items mid) (tl : Projected vs mid out) :
    Projected (v::vs) items out := by
  obtain ⟨good,a,get,eq⟩ := hd
  obtain ⟨gs,map,fin⟩ := tl.groups
  refine ⟨tl.final,?_,a::gs,?_,?_⟩
  · rw [List.all_cons,good,tl.opaqueItems]; rfl
  · rw [List.mapM_cons,get]; simp [map]
  · rw [fin,eq,List.append_assoc,List.flatten_cons]

theorem traceItems (d : TableModel tab tree) (lo : 1 < i) (upper : stop ≤ tab.limit)
    (lt : i < stop) (rows : ArrayRows tab tree stop i vs)
    (p : Acc items seen) (ok : loop tab stop n i seen items = some out) :
    Projected vs items out := by
  induction n generalizing i vs items seen with
  | zero => rw [loop] at ok; contradiction
  | succ n ih =>
    cases rows with
    | nil => omega
    | cons step le tail =>
      rw [loop] at ok
      obtain ⟨⟨seen',curr⟩,get,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨acc,hd⟩ := itemSpec d lo (by omega) p get
      apply Projected.cons hd
      dsimp only at ok
      split at ok
      · next more => exact ih (by omega) more tail acc ok
      · cases ok
        rw [emptyRows tail (by omega)]
        exact ⟨⟨seen',acc⟩,rfl,[],rfl,(List.append_nil _).symm⟩

theorem sound {raw model : Bytes} {a : Nat}
    (size : fits (4*replyMax) raw.length) (parsed : Provider.document raw = some (tree 1))
    (d : TableModel tab tree) (ok : project tab model = some (a,items)) :
    ∃ vs, HTTPS.decode model raw = some ⟨vs,items⟩ ∧ tree a = .arr vs ∧
      0 < a ∧ a < tab.limit ∧ (tab.row a).kind = 2 := by
  unfold project at ok
  obtain ⟨⟨j,init⟩,sel,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨fs,values,root,head,array,row,pos,bound,tag,rows⟩ := outer d sel
  obtain ⟨lt,ok⟩ := guarded ok
  obtain ⟨xs,run,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨non,ok⟩ := guarded ok
  cases ok
  have viewed := traceItems d (by omega) (d.next a pos bound).2 lt rows (emptyAcc init) run
  obtain ⟨_,fin⟩ := viewed.final
  have valid := fin.complete non
  obtain ⟨gs,map,e⟩ := viewed.groups
  have emit : Provider.project values = some items :=
    Option.map_eq_some_iff.mpr ⟨gs,map,e.symm⟩
  refine ⟨values,?_,row,pos,bound,tag⟩
  simp only [HTTPS.decode,guard,size,ite_true,pure,Option.bind_eq_bind,Option.bind_some,
    parsed,root,head,array,viewed.opaqueItems,emit,valid]

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
