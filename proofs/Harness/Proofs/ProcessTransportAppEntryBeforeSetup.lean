import Harness.Proofs.ServiceStringPostHistory
import Harness.Proofs.ProcessTransportAppEntryPrefix
import Harness.Proofs.ProcessTransportAppEntryCalls

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry.Config
open _root_.Harness.Spec.Headline (serviceUser mbedReturn)
open _root_.Harness.Proofs.ServiceObservable (TlsPending)
open Kernel.Spec.Machine (stackTop)
open _root_.Harness.Spec.ServiceSlot (pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.SpecBridge.ServiceSecurity (setupOpOfProof)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def Origin (r : KernelRun) (k m : Nat) : Prop :=
  ∃ n, k ≤ n ∧ n ≤ m ∧ serviceUser r n = true ∧ (slotCpu r n).RIP = pcAt 0x13f8 ∧
    ConfigPath r k n m

variable {r : KernelRun} {k n l m : Nat} {ops more : List Secure.SetupOp}

theorem Origin.low (start : Origin r k n) (le : n ≤ m)
    (user : serviceUser r m = true) (clean : CleanLow r n m) : Origin r k m := by
  obtain ⟨q,kq,qn,visit,ip,path⟩ := start
  exact ⟨q,kq,Nat.le_trans qn le,visit,ip,path.low le user clean⟩

theorem Origin.atCall (start : Origin r k n) (clear : (slotCpu r n).RIP ≠ pcAt 0x90) :
    SetupPrefix r k n := by
  obtain ⟨q,kq,qn,visit,ip,path⟩ := start
  exact ⟨q,kq,qn,visit,ip,path,clear⟩

theorem Origin.history (start : Origin r k n) : PostHistory r k n := by
  obtain ⟨q,kq,_,visit,ip,path⟩ := start
  exact PostHistory.ofConfig kq visit ip path

inductive Position where
  | config | host | bio | complete | invalid
  deriving DecidableEq

def update : Position → Secure.SetupOp → Position
  | .config, op =>
    if (setupOpOfProof op).fn ∈ configurationCalls then .config
    else match op with
      | .setup => .host
      | _ => .invalid
  | .host, .hostname => .bio
  | .bio, .bio => .complete
  | _, _ => .invalid

def Current (r : KernelRun) (k n : Nat) : Position → Prop
  | .config => Origin r k n
  | .host => PostBeforeHost r k n
  | .bio | .complete => PostHistory r k n
  | .invalid => True

def Forward (r : KernelRun) (k n m : Nat) (ops : List Secure.SetupOp) : Prop :=
  ∀ p, Current r k n p → Current r k m (ops.foldl update p)

def BeforeCall (r : KernelRun) (k n : Nat) (ops : List Secure.SetupOp) : Prop :=
  ∃ p, Current r k n p ∧ ops.foldl update p ≠ .invalid

theorem Forward.join (first : Forward r k n l ops) (second : Forward r k l m more) :
    Forward r k n m (ops ++ more) := by
  intro p prior
  rw [List.foldl_append]
  exact second _ (first p prior)

theorem Forward.advance (h : Forward r k n m ops)
    (prior : BeforeCall r k n (ops ++ more)) : BeforeCall r k m more := by
  obtain ⟨p,start,valid⟩ := prior
  rw [List.foldl_append] at valid
  exact ⟨_,h p start,valid⟩

theorem Forward.low (le : n ≤ m) (user : serviceUser r m = true)
    (gap : CleanLow r n m) : Forward r k n m [] := by
  intro p prior
  cases p with
  | config => exact Origin.low prior le user gap
  | host => exact PostBeforeHost.low prior le gap
  | bio | complete => exact PostHistory.low prior le gap
  | invalid => exact True.intro

theorem Forward.call {op : Secure.SetupOp} (later : n+1 < m)
    (entry : InLibrary r k n (n+1) (setupOpOfProof op).fn)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (n+1))))
    (pending : TlsPending r n (m-1))
    (back : mbedReturn (slotCpu r (n+1)) (slotCpu r m))
    (user : serviceUser r m = true)
    (region : ∀ x, n < x → x < m → serviceUser r x = true → CallbackSite (slotCpu r x).RIP)
    (src : (slotCpu r n).RIP ≠ pcAt 0x90) : Forward r k n m [op] := by
  intro p prior
  change Current r k m (update p op)
  cases p with
  | config =>
    have start : Origin r k n := prior
    by_cases member : (setupOpOfProof op).fn ∈ configurationCalls
    · have stays : update .config op = .config := by
        cases op <;> first | rfl | exact absurd member (by decide)
      rw [stays]
      obtain ⟨q,kq,qn,visit,ip,path⟩ := start
      exact ⟨q,kq,Nat.le_trans qn (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self n) later)),
        visit,ip,path.call later member entry outer pending back user region src⟩
    cases op
    case setup =>
      exact PostBeforeHost.setup (start.atCall src) later entry outer pending back user region src
    all_goals first | exact True.intro | exact (member (by decide)).elim
  | host =>
    cases op <;> try exact True.intro
    exact PostHistory.hostname prior later entry outer pending back user region src
  | bio =>
    cases op <;> try exact True.intro
    exact PostHistory.call prior later (show PostAllowed .mbedtls_ssl_set_bio by decide)
      entry outer pending back user region src
  | complete => exact True.intro
  | invalid => exact True.intro

theorem Forward.localOrder : Forward r k n m Secure.Setup.localOrder := by
  intro p _
  cases p <;> exact True.intro

theorem Forward.initializers : Forward r k n m [.stream,.config,.roots] := by
  intro p _
  cases p <;> exact True.intro

theorem BeforeCall.history (prior : BeforeCall r k n []) : PostHistory r k n := by
  obtain ⟨p,current,valid⟩ := prior
  cases p with
  | config => exact Origin.history current
  | host => exact PostBeforeHost.history current
  | bio | complete => exact current
  | invalid => exact (valid rfl).elim

theorem BeforeCall.setup (prior : BeforeCall r k n [.setup])
    (clear : (slotCpu r n).RIP ≠ pcAt 0x90) : SetupPrefix r k n := by
  obtain ⟨p,current,valid⟩ := prior
  cases p with
  | config => exact Origin.atCall current clear
  | _ => exact (valid rfl).elim

theorem BeforeCall.hostname (prior : BeforeCall r k n [.hostname]) :
    PostBeforeHost r k n := by
  obtain ⟨p,current,valid⟩ := prior
  cases p with
  | host => exact current
  | _ => exact (valid rfl).elim

private theorem invalidTail (ops : List Secure.SetupOp) :
    ops.foldl update .invalid = .invalid := by
  induction ops with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem readyAfterInit (origin : Origin r k n) (pre rest : List Secure.SetupOp)
    (order : [Secure.SetupOp.crypto,.defaults,.r1,.r4,.auth,.chain,.rng,.protocols,
      .setup,.hostname,.bio] = pre ++ rest) : BeforeCall r k n pre := by
  refine ⟨.config,origin,?_⟩
  intro bad
  have good : [Secure.SetupOp.crypto,.defaults,.r1,.r4,.auth,.chain,.rng,.protocols,
      .setup,.hostname,.bio].foldl update .config ≠ .invalid := by decide
  apply good
  rw [order,List.foldl_append,bad,invalidTail]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry.Config
