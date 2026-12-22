import Lean
import Kernel.Proofs.AssemblyQueueAdminLive
import Kernel.Proofs.AssemblyQueueProjection
import Kernel.Proofs.FlowCertTransportEarlyLaunch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold (ParkLocal)
set_option autoImplicit false

def LiveQueueRow (accepts : RowTest) (stop : RowPost) : Prop :=
  ∀ {w e sig b k i n ip}, PhysicalEntry ServiceVisits w e sig b k i → IssuedCall w e sig b k i n ip →
    accepts (regRax (traceWith e sig b k).cpu).toNat i (traceWith e sig b) k →
    LiveQueueCut e sig b k (traceWith e sig b k) →
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      stop w e sig b k i l y ∧ Transfer (traceWith e sig b) k l ∧
      ParkLocal (traceWith e sig b) l y ∧ LiveQueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1))

def LiveQueueTrap : Prop :=
  ∀ {w e sig b k i}, PhysicalEntry ServiceVisits w e sig b k i →
    UserRun.AtTrap w sig (k+1) i (traceWith e sig b (k+1)) →
    LiveQueueCut e sig b k (traceWith e sig b k) →
    PhysicalPlan VisitInvariant w e sig b (fun l y =>
      Scanned w e sig b k l y ∧ ParkLocal (traceWith e sig b) l y ∧ LiveQueueCut e sig b l y)
      (k+1) (traceWith e sig b (k+1))

def LiveQueueTail (stop : RowPost) : Prop :=
  ∀ {w e sig b k i l y}, AtCut VisitInvariant w e sig b k l y →
    stop w e sig b k i l y → Transfer (traceWith e sig b) k l → ParkLocal (traceWith e sig b) l y →
    LiveQueueCut e sig b l y →
    PhysicalPlan VisitInvariant w e sig b (fun r f =>
      Scanned w e sig b k r f ∧ ParkLocal (traceWith e sig b) r f ∧ LiveQueueCut e sig b r f) l y

def LiveQueueVisits : Invariant := fun w e sig b k x =>
  ServiceVisits w e sig b k x ∧ (VisitUserCut e sig b k x → LiveQueueCut e sig b k x)

def liveQueuePoll : Invariant := fun w e sig b k x =>
  familyPoll w e sig b k x ∧ ParkLocal (traceWith e sig b) k x ∧ LiveQueueCut e sig b k x

def seenLiveQueuePoll : Invariant := fun w e sig b k x =>
  liveQueuePoll w e sig b k x ∧ ∃ j ≤ k, (traceWith e sig b j).cpu.CPL = 3

end Kernel.Proofs.Direct.NetRun.DenialVisit

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (ServiceParent VisitInvariant AtCut WaitSlotAt LiveQueueCut)
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false

def LiveParkDispatcher : Prop :=
  ∀ {w e sig b start u ret idle first n flag k x j a},
    AtCut VisitInvariant w e sig b start j a →
    ParkHandler w e sig b u ret idle first n flag k x j a →
    RunGuardCold.ParkPrefix first n x.cpu.external →
    WaitSlotAt (roundSlot first n) a →
    (roundSlot first n = 0 →
      (procWord (roundSlot first n) x.cpu.external 14).toNat ∈ [0,1,2,3,30] →
      Transport.blockedRetry FsRun.lm pin (traceWith e sig b) j) →
    RankedVisitInputs a → ServiceParent a.cpu.external →
    LiveQueueCut e sig b j a →
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (PhysicalParkTick VisitInvariant w e sig b) m j a
      (fun l y => ParkReturn w e sig b u ret idle flag
        (procWord (roundSlot first n) x.cpu.external 14) j a m l y ∧
        ServiceParent y.cpu.external ∧ RankedVisitInputs y ∧ LiveQueueCut e sig b l y)

end Kernel.Proofs.Direct.RunGuardCold

namespace Kernel.Proofs.Direct.LiveReplay
open Lean Elab Command
open NetRun.DenialVisit

private def rules : List (Name × Name) :=
  [(``QueueCut, ``LiveQueueCut),
   (``QueueRow, ``LiveQueueRow),
   (``QueueTrap, ``LiveQueueTrap),
   (``QueueTail, ``LiveQueueTail),
   (``QueueVisits, ``LiveQueueVisits),
   (``queuePoll, ``liveQueuePoll),
   (``seenQueuePoll, ``seenLiveQueuePoll),
   (``RunGuardCold.ParkQueueDispatcher, ``RunGuardCold.LiveParkDispatcher),
   (``QueueCut.quiet, ``LiveQueueCut.quiet),
   (``QueueCut.guarded, ``LiveQueueCut.guarded),
   (``QueueCut.retire, ``LiveQueueCut.retire),
   (``QueueCut.entry, ``LiveQueueCut.entry),
   (``QueueCut.fresh, ``LiveQueueCut.fresh),
   (``Assembly.Slice.firstQueueOfAdmin, ``LiveQueueCut.first)]

private def target (n : Name) : Name :=
  `Kernel.Proofs.Direct.LiveReplay.Checked ++ n

private def replacement (env : Environment) (n : Name) : Option Name :=
  match rules.find? (·.1 == n) with
  | some (_,m) => some m
  | none => if env.contains (target n) then some (target n) else none

private def translate (env : Environment) (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n us => (replacement env n).map fun m => .const m us
    | _ => none

private partial def recheck (n : Name) : StateRefT NameSet CoreM Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let env ← getEnv
  if (replacement env n).isSome then return
  let some ci := env.find? n | return
  unless ci.type.getUsedConstants.any (fun a => (replacement env a).isSome) do return
  let body ← match ci with
    | .thmInfo d => pure d.value
    | .defnInfo d =>
      let .str _ base := n | return
      unless base.startsWith "match_" do return
      pure d.value
    | _ => return
  for c in body.getUsedConstants do
    if (`Kernel.Proofs.Direct).isPrefixOf c || (`_private.Kernel.Proofs).isPrefixOf c then
      recheck c
  let env ← getEnv
  let name := target n
  let type := translate env ci.type
  let value := translate env body
  let levelParams := ci.levelParams
  try
    match ci with
    | .thmInfo _ => addDecl (.thmDecl { name, type, value, levelParams })
    | .defnInfo d =>
      addDecl (.defnDecl { name, type, value, levelParams, hints := d.hints, safety := d.safety })
    | _ => return
  catch ex =>
    throwError "Could not recheck {n}\n{ex.toMessageData}"

elab "live_queue " id:ident : command => do
  let n := `Kernel.Proofs.Direct ++ id.getId
  discard <| liftCoreM ((recheck n).run {})
  unless (← getEnv).contains (target n) do
    throwError "No queue theorem produced for {n}"

end Kernel.Proofs.Direct.LiveReplay
