import Harness.Proofs.ControllerProvenance
import Harness.Spec.Agent.Service

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace JobChannel.HTTPS.Agent
open Harness.Spec.Runtime
open Pipes (sent taken read written Frames)
open Disclosure hiding sent
open _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Workspace (Scenario Initial commandIndex)
variable {r : KernelRun} {k n i : Nat} {s : Service} {out : NicResult}
variable {server : ProviderLog} {call : Call}

theorem attribution (h : Follows r k n s) (verified : Core.assurance r k n s)
    (auth : Authenticated s.receipts server)
    (idx : (offered (s.book n).replies)[i]? = some call) :
    CameFrom r k n s server i call := by
  have cert : Assurance s.settings s.receipts (s.book n)
      (sent r k n .reply) (sent r k n .result) (taken r k n .command) := verified
  have origin := h.consistent.valid.origin (List.mem_of_getElem? idx)
  obtain ⟨d,mem,log,fields⟩ := cert.named auth origin
  obtain ⟨a,b,lt,time,send,resp,prior,real,_⟩ := h.acceptance auth mem
  exact ⟨idx,d,mem,log,fields,a,b,lt,time,send,resp,prior,real⟩

theorem toolOrigins (h : Follows r k n s) (verified : Core.assurance r k n s)
    (auth : Authenticated s.receipts server) (init : Initial) (scenario : Scenario)
    (fuel stop : Nat) : ToolOrigins r k n s server init scenario fuel stop := by
  unfold Core.assurance at verified
  have work := verified.localEffects init scenario fuel stop
  obtain ⟨cs,order,eq,unique,_,_⟩ := work.occurrences
  have each : ∀ i c, cs[i]? = some c → CameFrom r k n s server i c := by
    intro i c pos
    apply attribution h verified auth
    obtain ⟨tail,alls⟩ := order
    rw [← alls,List.getElem?_append_left (List.getElem?_eq_some_iff.mp pos).choose,pos]
  refine ⟨work,⟨cs,order,eq,unique,each⟩,?_⟩
  intro e mem i index
  have frames : commandsAt r k n fuel <+: cs.map Call.frame := by
    unfold commandsAt
    rw [eq]
    exact List.prefix_rfl
  obtain ⟨c,a,atCall,parsed,valid,tool,args⟩ := Workspace.call_origin init frames stop mem index
  refine ⟨c,a,each i c atCall,?_,parsed,valid,tool,args⟩
  rw [commandsAt,eq,List.getElem?_map,atCall]
  rfl

theorem noCommandBytes (h : Follows r k n s) (data : Core.Emits r k n s.settings.cfg)
    (pipes : Frames r k n) (auth : Authenticated s.receipts server)
    (absent : ∀ turn body raw, ¬ server responses s.settings.runId turn body raw) :
    sent r k n .command = [] ∧ taken r k n .command = [] := by
  have cert := data.authorized h pipes
  unfold Core.assurance at cert
  obtain ⟨nil,none⟩ := cert.noCommands auth (by rw [h.site]; exact absent)
  have bound := data.commands
  rw [HTTPS.planned,(Circuit.projected _).1,nil] at bound
  exact ⟨List.eq_nil_of_prefix_nil bound,none⟩

end JobChannel.HTTPS.Agent
