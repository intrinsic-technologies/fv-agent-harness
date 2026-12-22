import Kernel.Proofs.AssemblyStartup
import Kernel.Proofs.SysTransitionPidFirst
import Kernel.Proofs.ScheduleRunVisit
import Kernel.Proofs.UserRunMapped
import Kernel.Proofs.UserRunPauses
import Kernel.Proofs.SysTransitionPidPending

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b x y a : PlatformState} {k i n : Nat} {Z : Resume.Post} {P : Check}

namespace Slice
open X86 X86Proofs Kernel.Spec.PageTable
open SlotModel.SysTransition (IssuedCall PidVisit PidPending)
open SlotModel.Schedule (owner current Visit VisitStep successor change_to_user)
open Direct.Schedule (procTF)

variable {j l t m n : Nat} {c d z : PlatformState} {ip entry sp : Addr} {o : StepObs}

structure Peer (x : PlatformState) (entry sp : Addr) : Prop where
  owned : owner x.cpu.external = 0
  context : RoleLoader.Context x.cpu.external 1 entry sp
  ipLow : entry.toNat < 2^47
  spLow : sp.toNat < 2^47

structure Ready (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n : Nat) (ip entry sp : Addr) (k : Nat) (x : PlatformState) : Prop where
  pid : PidVisit w e sig b j n 0 ip k x
  peer : Peer x entry sp
  current : SlotModel.Schedule.current x.cpu.external = 0
  runnable : memLoad x.cpu.external (ProcessRun.fieldAddr 1 688) 32 = 1
  saved : memLoad x.cpu.external (procTF 0 + 112) 64 = 1
  source : RoleLoader.Context (traceWith e sig b j).cpu.external 1 entry sp

structure Returned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n : Nat) (ip entry sp : Addr) (k : Nat)
    (x : PlatformState) (l : Nat) (y : PlatformState) : Prop where
  queued : Ready w e sig b j n ip entry sp k x
  visit : Visit w e sig 0 entry sp k x l y
  pending : PidPending (traceWith e sig b) j 0 1 x y
  saved : memLoad y.cpu.external (procTF 0 + 112) 64 = 1
  rax : y.cpu.GPR[0] = 0
  rip : y.cpu.RIP = entry
  rsp : y.cpu.GPR[4] = sp

theorem Ready.finish (q : Ready w e sig b j n ip entry sp k x)
    (visit : Visit w e sig 0 entry sp k x l y) :
    Returned w e sig b j n ip entry sp k x l y := by
  obtain ⟨_,_,_,_,_,changed,_,fresh⟩ := id visit
  obtain ⟨_,_,_,_,_,_,rest,pop,_,_,out,_⟩ := fresh
  obtain ⟨pending,saved,rax,rip,rsp⟩ :=
    q.pid.queued.firstSwitch q.pid.firstPid q.source (changed.preserved 0).held
      (changed.preserved 1).held rest pop out.entered
  exact ⟨q,visit,pending,saved,rax,rip,rsp⟩

theorem Ready.select (q : Ready w e sig b j n ip entry sp k x) :
    Resume.PlanCost e sig (VisitStep w e sig 0) 240 k x
      (Returned w e sig b j n ip entry sp k x) := by
  have a := q.pid.queued
  apply (change_to_user (k := k) (sig := sig) (ip := entry) (sp := sp)
    q.pid.issued.env a.selected a.answer.toAtSchedule q.current q.peer.owned q.runnable
    q.peer.context q.peer.ipLow q.peer.spLow).weaken
  exact q.finish

theorem dispatch (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 31)
    (u : User w e sig b i a 0) (first : Registry.FirstState (traceWith e sig b) i)
    (atI : traceWith e sig b i = a)
    (path : Span e sig (UserRun.UserEdge w e sig b 0) i a j (traceWith e sig b j))
    (peer : Peer a entry sp) :
    ∃ cost, (cost = 202 ∨ cost = 215) ∧
      Resume.PlanCost e sig (Tick w e sig b) cost (j+1) (traceWith e sig b (j+1))
        (Ready w e sig b j n ip entry sp) := by
  obtain ⟨cost,amount,plan⟩ := call.firstPick nr u.cpu first atI path peer.owned peer.context
  refine ⟨cost,amount,plan.weaken ?_⟩
  rintro k x ⟨pid,cur,owned,run,ctx,saved⟩
  exact ⟨pid,⟨owned,ctx,peer.ipLow,peer.spLow⟩,cur,run,saved,
    UserRun.UserEdge.savedContext path u.cpu peer.context⟩

def Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check :=
  fun k x y o => Tick w e sig b k x y o ∨ VisitStep w e sig 0 k x y o

theorem Step.replay (s : Step w e sig b k x y o) : BootPair.ModelReplay w e sig k x :=
  by
    rcases s with h | c | f
    · exact h.replay
    · exact c.check.modelReplay
    · exact f.checked.modelReplay

def Result (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n : Nat) (ip entry sp : Addr) (cost l : Nat)
    (y : PlatformState) : Prop :=
  ∃ k x, j+1+cost ≤ k ∧ k+240 ≤ l ∧
    Span e sig (Tick w e sig b) (j+1) (traceWith e sig b (j+1)) k x ∧
    Span e sig (VisitStep w e sig 0) k x l y ∧ Returned w e sig b j n ip entry sp k x l y

theorem afterCall (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 31)
    (u : User w e sig b i a 0) (first : Registry.FirstState (traceWith e sig b) i)
    (atI : traceWith e sig b i = a)
    (path : Span e sig (UserRun.UserEdge w e sig b 0) i a j (traceWith e sig b j))
    (peer : Peer a entry sp) :
    ∃ cost, (cost = 202 ∨ cost = 215) ∧
      Resume.PlanCost e sig (Step w e sig b) (cost+240) (j+1) (traceWith e sig b (j+1))
        (Result w e sig b j n ip entry sp cost) := by
  obtain ⟨cost,size,plan⟩ := dispatch call nr u first atI path peer
  refine ⟨cost,size,(plan.history.map (Q := Step w e sig b)
    (fun _ _ _ _ _ h => .inl h)).bind (m := 240) ?_⟩
  rintro k x ⟨pre,lo,q⟩
  apply (q.select.history.map (Q := Step w e sig b) (fun _ _ _ _ _ h => .inr h)).weaken
  rintro l y ⟨tail,hi,result⟩
  exact ⟨k,x,lo,hi,pre,tail,result⟩

end Slice
end Kernel.Proofs.Direct.Assembly
