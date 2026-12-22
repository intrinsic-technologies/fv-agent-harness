import Harness.Proofs.ProcessResultPumpSpec
import Harness.Proofs.ProcessToolsCut

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ProcessResults.Run
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessDisclosure

theorem pumpRoute {s t : CPU} (p : ToolsTrace.LocalPath ToolsEffects.body1c35 s t) :
    ProcessTools.Path ProcessTools.OffGate s t := by
  induction p with
  | nil => exact .nil _
  | @cons s _ _ member step _ ih =>
    refine .cons ⟨?_,?_⟩ step ih
    · intro eq
      have low := member.1
      rw [eq] at low
      exact (by decide : ¬ (pcAt ToolsEffects.body1c35.base).toNat ≤ ToolIO.toolArgsReturnPC.toNat) low
    · intro eq
      have low := member.1
      rw [eq] at low
      exact (by decide : ¬ (pcAt ToolsEffects.body1c35.base).toNat ≤ ToolIO.dispatchPC.toNat) low

theorem pumpSteps {s t : CPU} (p : ProcessTools.Path ProcessTools.OffGate s t) : Route s t := by
  induction p with
  | nil => exact .nil _
  | cons _ step _ ih => exact .cons step ih

structure PumpCall (s : CPU) : Prop where
  number : (gpr s 0).toNat ∈ [0,5,24,30]
  fd : gpr s 0 = 0 ∨ gpr s 0 = 5 → gpr s 7 = 2
  poll : gpr s 0 = 30 → gpr s 6 = 1 ∧ Resident s.external (gpr s 7) (le32 2) ∧ Area (gpr s 7) 4

def PumpPrefix (r : KernelRun) (k : Nat) (es : List ResultIO.Event) : Prop :=
  ∃ first fork shut row prev, es = first :: fork :: shut :: prev ∧
    Opened r k row first fork shut ∧ Capture.Pump r prev

theorem waitPrefix {s : CPU} {r : KernelRun} {k : Nat} {es : List ResultIO.Event} (nr : gpr s 0 = 24) :
    gpr s 0 = 0 ∨ gpr s 0 = 30 ∨ gpr s 0 = 5 → PumpPrefix r k es := by
  intro bad
  rw [nr] at bad
  exact False.elim ((by decide : ¬ ((24#64) = 0 ∨ (24#64) = 30 ∨ (24#64) = 5)) bad)

structure PumpSession (r : KernelRun) (k n i : Nat) (f : Frame) (a : Tools.Action) (live : Live) (stop : Prop) : Prop where
  past : ∀ {es j s}, live es j s → Past r k j i f es
  bound : ∀ {es j s}, live es j s → j ≤ k+n
  here : ∀ {es j s}, live es j s → ProcessTools.Sample r j 1 s
  maps : ∀ {es j s}, live es j s → ProcessTools.Mappings (r.state j) 1
  route : ∀ {es j s t}, live es j s → ProcessTools.Path ProcessTools.OffGate s t →
    stop ∨ ∃ l, j ≤ l ∧ live es l t
  resume : ∀ {es j s pc}, live es j s → Request s pc → PumpCall s →
    (gpr s 0 = 0 ∨ gpr s 0 = 30 ∨ gpr s 0 = 5 → PumpPrefix r k es) →
    stop ∨ ∃ e t, j ≤ e.issue ∧ live es e.issue s ∧ Resume r k n e s t pc ∧ live (es ++ [e]) e.resume t

def PartialPump (r : KernelRun) (k n : Nat) : Prop :=
  ∀ {i f a live j s t row first fork shut stop}, PumpSession r k n i f a live stop → a.tool = .run →
    Entry s f a → live [first,fork,shut] j t → Parent a s t 0x1c78 →
    Opened r k row first fork shut → (gpr t 14).toInt = fork.code r →
    memLoad t.external (gpr t 5 + (-48#64)) 32 = 2 →
    stop ∨ ∃ (reads : List ResultIO.Event) (close : ResultIO.Event) (all : Bytes) (eof : Bool) (u : CPU),
      j ≤ close.resume ∧ live (first :: fork :: shut :: (reads ++ [close])) close.resume u ∧
      Parent a s u 0x1d10 ∧ Capture.Window r k n row first fork shut reads close ∧
      ResultIO.Drain r row reads all eof ∧ (gpr u 14).toInt = fork.code r ∧
      (gpr u 3).toNat = (all.take ResultIO.captureLimit).length ∧
      Resident u.external 0x100042350 (all.take ResultIO.captureLimit)

theorem PumpSession.ofSession {r : KernelRun} {k n i : Nat} {f : Frame} {a : Tools.Action}
    {live : Live} (session : Session r k n i f a live) : PumpSession r k n i f a live False where
  past := session.past
  bound := session.bound
  here := session.here
  maps := session.maps
  route := fun now path => .inr (session.route now (pumpSteps path))
  resume := fun now req _ _ => .inr (session.resume now req)

theorem pump_of_partial {r : KernelRun} {k n : Nat} (p : PartialPump r k n) : Pump r k n := by
  intro i f a live j s t row first fork shut session tool entry now parent opened pid fd
  exact (p (.ofSession session) tool entry now parent opened pid fd).resolve_left id

end JobChannel.HTTPS.Agent.ProcessResults.Run
