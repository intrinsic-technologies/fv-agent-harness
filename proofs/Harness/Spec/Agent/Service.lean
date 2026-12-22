import Harness.Spec.Agent.Page
import Harness.Spec.Agent.PipesTape
import Harness.Spec.Agent.ControllerConfig
import Harness.Spec.Channel.HTTPS.Origin
import Harness.Spec.Channel.HTTPS.Approval
import Harness.Spec.Channel.HTTPS.Reconstruct

variable [deployment : Harness.Spec.Deployment]
set_option autoImplicit false

namespace JobChannel.HTTPS.Agent
open Harness.Spec.Runtime
open Pipes (sent taken read written Frames Tape issued acquired)
open Disclosure hiding sent
open _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Workspace (Scenario Initial commandIndex)

abbrev AppInput := Disclosure.Input

structure Service where
  settings : Settings
  receipts : Receipts
  stage : Nat → Stage
  event : Nat → AppInput

def disabled : Stage := .stopped emptyBook none

def beginAt (r : KernelRun) (k : Nat) :=
  if (Page.launch r k).1.isSome then ready else disabled

def Service.book (s : Service) (n : Nat) := (s.stage n).book

def Service.tape (s : Service) (k n : Nat) : List AppInput :=
  List.replicate k (.tick .idle) ++ (List.range n).map s.event

structure Follows (r : KernelRun) (k n : Nat) (s : Service) : Prop where
  start : s.stage 0 = beginAt r k
  label : ∀ launch, (Page.launch r k).1 = some launch → s.settings.runId = launch.id.data.toList
  site : s.settings.site = responses
  fixed : Provider.Fixed s.settings.cfg s.settings.schema
  event : ∀ i < n, Move s.settings s.receipts (taken r k i .request)
      (s.stage i) (s.event i) (s.stage (i+1))
  output : ∀ i < n, Next (sent r k i .reply) (written r k i .reply) (s.stage i).out

structure ClientTrace where
  receipts : Receipts
  event : Nat → AppInput
  stage : Nat → Stage

def label (r : KernelRun) (k : Nat) :=
  ((Page.launch r k).1.map fun a => a.id.data.toList).getD []

def settings (r : KernelRun) (k : Nat) (ed : Controller.Edition) : Settings :=
  ⟨responses,label r k,Controller.owner ed,Controller.schema⟩

def service (r : KernelRun) (k : Nat) (ed : Controller.Edition) (a : ClientTrace) : Service :=
  ⟨settings r k ed,a.receipts,a.stage,a.event⟩

structure Client (r : KernelRun) (k n : Nat) (ed : Controller.Edition) (a : ClientTrace) : Prop where
  entry : a.stage 0 = beginAt r k
  action : ∀ i < n, Move (settings r k ed) a.receipts (taken r k i .request)
    (a.stage i) (a.event i) (a.stage (i+1))
  publish : ∀ i < n, Next (sent r k i .reply) (written r k i .reply) (a.stage i).out

structure ServiceSteps (r : KernelRun) (k n : Nat) (ed : Controller.Edition)
    (a : ClientTrace) (tape : Tape) : Prop where
  entry : a.stage 0 = beginAt r k
  action : ∀ i < n, Move (settings r k ed) a.receipts (acquired tape i .request)
    (a.stage i) (a.event i) (a.stage (i+1))
  source : ∀ i < n, ∀ bytes, (tape i).event = .send .reply bytes →
    Next (issued tape i .reply) bytes (a.stage i).out

namespace Core

structure Emits (r : KernelRun) (k n : Nat) (cfg : Config) : Prop where
  requests : sent r k n .request <+: HTTPS.planned cfg (sent r k n .reply) (sent r k n .result) .request
  commands : sent r k n .command <+: HTTPS.planned cfg (sent r k n .reply) (sent r k n .result) .command

def assurance (r : KernelRun) (k n : Nat) (s : Service) :=
  Assurance s.settings s.receipts (s.book n)
    (sent r k n .reply) (sent r k n .result) (taken r k n .command)

end Core

def CameFrom (r : KernelRun) (k n : Nat) (s : Service)
    (server : ProviderLog) (i : Nat) (c : Call) : Prop :=
  (offered (s.book n).replies)[i]? = some c ∧
  ∃ d ∈ (s.book n).replies,
    Recorded s.settings server (s.book n) (sent r k n .reply) (sent r k n .result) d ∧
    (∃ fields, Provider.Value.obj fields ∈ d.answer.output ∧ Provider.Names fields c) ∧
    ∃ a b, a < b ∧ b < n ∧ s.event a = .send d.post.body ∧ s.event b = .response d.raw ∧
      (requests (s.book a) ++ (Frame.request d.post.query).bytes) <+: taken r k a .request ∧
      server responses s.settings.runId d.post.turn d.post.body d.raw

def commandsAt (r : KernelRun) (k n fuel : Nat) :=
  drain .command fuel (taken r k n .command)

structure ToolOrigins (r : KernelRun) (k n : Nat) (s : Service) (server : ProviderLog)
    (init : Initial) (scenario : Scenario) (fuel stop : Nat) : Prop where
  localRun : Local s.settings s.receipts (s.book n) init scenario (commandsAt r k n fuel) stop
  ordered : ∃ cs : List Call, cs <+: offered (s.book n).replies ∧
    commandsAt r k n fuel = cs.map Call.frame ∧ (cs.map Call.id).Nodup ∧
    ∀ i c, cs[i]? = some c → CameFrom r k n s server i c
  indexed : ∀ e ∈ Workspace.trace init scenario (commandsAt r k n fuel) stop,
    ∀ i, commandIndex e.request = some i →
    ∃ c a, CameFrom r k n s server i c ∧
      (commandsAt r k n fuel)[i]? = some c.frame ∧
      Tools.prepare c.frame = some a ∧ Tools.ValidAction c.frame a ∧
      c.tool = a.tool ∧ c.args = c.frame.body

structure Session where
  run : KernelRun
  start : Nat
  steps : Nat
  outcome : NicResult
  edition : Controller.Edition
  trace : ClientTrace

def Session.app (x : Session) := service x.run x.start x.edition x.trace
def Session.tape (x : Session) := x.app.tape x.start x.steps
def Session.clock (x : Session) := x.start + x.steps

structure Boundary (x : Session) : Prop where
  first : First cuts x.run x.start x.outcome
  client : Client x.run x.start x.steps x.edition x.trace

structure Offline (x : Session) : Prop where
  messages : x.tape.filterMap asMessage = []
  posts : x.tape.filterMap Disclosure.sent = []
  failureOnly : sent x.run x.start x.steps .reply <+: failure.bytes
  silent : sent x.run x.start x.steps .command = [] ∧ taken x.run x.start x.steps .command = []

structure Integrity (x : Session) (server : ProviderLog) : Prop where
  launch : Page.Entered x.run x.start x.outcome
  rings : Frames x.run x.start x.steps
  flow : Follows x.run x.start x.steps x.app
  releases : Release x.app.settings x.trace.receipts (x.app.book x.steps) x.tape
  agent : Core.Emits x.run x.start x.steps (Controller.owner x.edition)
  protocol : Core.assurance x.run x.start x.steps x.app
  tools : ∀ init scenario fuel stop, ToolOrigins x.run x.start x.steps x.app server
    init scenario fuel stop
  noReplies : (∀ t body raw, ¬ server responses x.app.settings.runId t body raw) →
    sent x.run x.start x.steps .command = [] ∧ taken x.run x.start x.steps .command = []
  offline : Page.offline x.run x.outcome → Offline x

end JobChannel.HTTPS.Agent
