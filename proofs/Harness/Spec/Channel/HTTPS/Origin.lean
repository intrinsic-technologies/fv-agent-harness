import Harness.Spec.Channel.HTTPS.Interface

/-! Provider honesty and freshness across boots are separate questions. -/
set_option autoImplicit false
namespace JobChannel.HTTPS
open _root_.JobChannel.Harness Provider

/-- The endpoint and run label are fixed when the machine is started. They identify
a session in the provider's log and are not extra fields sent to the API. -/
abbrev ProviderLog := Endpoint → Bytes → Nat → Bytes → Bytes → Prop

/-- The authentication and connection-binding assumption. A body that
happens to parse does not establish it. -/
def Authenticated (peer : Receipts) (server : ProviderLog) :=
  ∀ p raw, peer p raw → server p.site p.runId p.turn p.body raw

def Recorded (j : Settings) (server : ProviderLog) (s : Book) (raw results : Bytes)
    (d : Delivery) : Prop :=
  let p := d.post
  p.site = j.site ∧ p.runId = j.runId ∧ s.log[p.turn]? = some p ∧
    (expected .request (agent j.cfg raw results).writes)[p.turn]? = some (Frame.request p.query) ∧
    server j.site j.runId p.turn p.body d.raw ∧ Accepted j.cfg.model d.raw d.answer

def Named (j : Settings) (server : ProviderLog) (s : Book) (raw results : Bytes) (c : Call) :=
  ∃ d ∈ s.replies, Recorded j server s raw results d ∧
    ∃ fields, Value.obj fields ∈ d.answer.output ∧ Names fields c

variable {j : Settings} {server : ProviderLog} {peer : Receipts} {s : Book}
  {raw results cmds : Bytes} {d : Delivery} {p : Post}

theorem Accounted.position (h : Accounted j peer s.log p) :
    s.log[p.turn]? = some p := by
  obtain ⟨old,rs,_,⟨tail,eq⟩,_,found⟩ := h
  have index : p.turn = old.log.length := (congrArg Post.turn found).symm
  rw [index,← eq,List.append_assoc,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem Assurance.recorded (h : Assurance j peer s raw results cmds)
    (tls : Authenticated peer server) (mem : d ∈ s.replies) :
    Recorded j server s raw results d := by
  obtain ⟨atTurn,post,received,checked⟩ := h.matched.2 d mem
  obtain ⟨site,idx,_⟩ := post.fixed
  refine ⟨site,idx,post.position,?_,?_,checked⟩
  · obtain ⟨more,eq⟩ := h.matched.1
    have lt := (List.getElem?_eq_some_iff.mp atTurn).choose
    rw [← eq,List.getElem?_append_left lt]
    exact atTurn
  · rw [← site,← idx]
    exact tls _ _ received

theorem Assurance.named (h : Assurance j peer s raw results cmds)
    (tls : Authenticated peer server) {c : Call} (source : Origin j peer s c) :
    Named j server s raw results c := by
  obtain ⟨item,mem,_,_,_,fields⟩ := source
  exact ⟨item,mem,h.recorded tls mem,fields⟩

theorem Assurance.noCommands (h : Assurance j peer s raw results cmds)
    (tls : Authenticated peer server)
    (none : ∀ turn body response, ¬server j.site j.runId turn body response) :
    Circuit.commandsOf (agent j.cfg raw results).writes = [] ∧
      cmds = [] := by
  have empty : s.replies = [] := by
    cases eq : s.replies with
    | nil => rfl
    | cons d ds =>
      obtain ⟨_,_,_,_,real,_⟩ := h.recorded tls (d := d) (by rw [eq]; exact List.mem_cons_self)
      exact (none _ _ _ real).elim
  have all := h.commands
  rw [empty,show offered [] = [] by rfl] at all
  have noCalls := List.eq_nil_of_prefix_nil all
  have data := h.commandBytes
  rw [planned,(Circuit.projected _).1,noCalls] at data
  exact ⟨noCalls,List.eq_nil_of_prefix_nil data⟩

end JobChannel.HTTPS
