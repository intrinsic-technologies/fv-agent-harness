import Harness.Proofs.ServiceDecodePartMeaning

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
open _root_.JobChannel.Harness Fields
variable {tab : Table} {tree : Nat → Provider.Value} {i j k n stop : Nat}
  {f g : Index} {ms : List Member} {m : Member} {bs : Bytes}
  {name : String} {items out : List Item} {seen seen' : List Bytes}
  {vs : List Provider.Value}

variable {kind : String} {mode : Bool} {mid : List Item} {v : Provider.Value}

theorem Content.cons (hd : Content mode kind [v] items mid)
    (tl : Content mode kind vs mid out) : Content mode kind (v :: vs) items out := by
  cases mode with
  | false =>
    simp only [Content,Bool.false_eq_true,ite_false,List.all_cons,List.all_nil,Bool.and_true,
      Bool.and_eq_true] at hd tl ⊢
    exact ⟨⟨hd.1,tl.1⟩,tl.2.trans hd.2⟩
  | true =>
    simp only [Content,ite_true] at hd tl ⊢
    intro e
    obtain ⟨a,ha,hmid⟩ := hd e
    obtain ⟨b,hb,hout⟩ := tl e
    rw [List.mapM_cons] at ha
    obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp ha
    change some [x] = some a at rest
    cases rest
    refine ⟨x::b,?_,?_⟩
    · rw [List.mapM_cons,hx]; simp [hb]
    · rw [hout,hmid,List.append_assoc]; rfl

theorem partList (d : TableModel tab tree) (lo : 1 < i) (upper : (tab.row j).next ≤ tab.limit)
    (lt : i < (tab.row j).next) (rows : ArrayRows tab tree (tab.row j).next i vs)
    (p : Acc items seen) (ok : Parts.loop tab mode (literal kind) j n i items = some out) :
    Acc out seen ∧ Content mode kind vs items out := by
  induction n generalizing i vs items with
  | zero => rw [Parts.loop] at ok; contradiction
  | succ n ih =>
    cases rows with
    | nil => omega
    | cons step le tail =>
      rw [Parts.loop] at ok
      split at ok <;> try contradiction
      next curr eq =>
        obtain ⟨acc,hd⟩ := partMeaning d lo (by omega) p eq
        split at ok
        · next less =>
          obtain ⟨final,tl⟩ := ih (by omega) less tail acc ok
          exact ⟨final,hd.cons tl⟩
        · cases ok
          rw [emptyRows tail (by omega)]
          exact ⟨acc,hd⟩

variable {fs : Provider.Members}

theorem messageBody (h : Field tab tree fs "content" j) (p : Acc items seen)
    (ok : Parts.parts tab true (literal "output_text") j items = some out) :
    Acc out seen ∧ ∃ vs xs, Provider.array fs "content" = some vs ∧ vs.isEmpty = false ∧
      vs.mapM Provider.messageText = some xs ∧ out = items ++ xs.map Item.message := by
  unfold Parts.parts at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i tag
  obtain ⟨pos,vs,_,rows,look⟩ := h.arr tag
  obtain ⟨step,upper⟩ := h.spec.next j pos h.bound
  have less : j+1 < (tab.row j).next := by
    apply Nat.lt_of_not_ge
    intro no
    rw [ite_eq_left (show true = true ∧ j+1 = (tab.row j).next from ⟨rfl,by omega⟩)] at ok
    contradiction
  rw [ite_eq_right (by omega : ¬(true = true ∧ j+1 = (tab.row j).next)),ite_eq_left less] at ok
  obtain ⟨acc,contents⟩ := partList h.spec (by omega) upper less rows p ok
  obtain ⟨xs,map,eq⟩ := contents rfl
  refine ⟨acc,vs,xs,?_,?_,map,eq⟩
  · rw [Provider.array,look]
  · have non : ∀ {a}, ArrayRows tab tree (tab.row j).next a vs → a < (tab.row j).next →
        vs.isEmpty = false := by
      intro a r lt; cases r <;> first | omega | rfl
    exact non rows less

theorem asideBody (h : Field tab tree fs name j) (p : Acc items seen)
    (ok : Parts.parts tab false (literal kind) j items = some out) :
    out = items ∧ Provider.optional fs name (Provider.elementsAre (Provider.aside kind)) = true := by
  unfold Parts.parts at ok
  split at ok
  · next z =>
    change some items = some out at ok
    cases ok
    exact ⟨rfl,by rw [Provider.optional,h.missing z]⟩
  split at ok <;> try contradiction
  rename_i tag
  obtain ⟨pos,vs,_,rows,look⟩ := h.arr tag
  obtain ⟨step,upper⟩ := h.spec.next j pos h.bound
  rw [Provider.optional,look]
  change out = items ∧ vs.all (Provider.aside kind) = true
  rw [ite_eq_right (by simp : ¬(false = true ∧ j+1 = (tab.row j).next))] at ok
  split at ok
  · next less =>
    have c := (partList h.spec (by omega) upper less rows p ok).2
    exact And.symm c
  · cases ok; rw [emptyRows rows (by omega)]; exact ⟨rfl,rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
