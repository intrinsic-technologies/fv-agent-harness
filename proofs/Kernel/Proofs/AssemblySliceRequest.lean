import Kernel.Proofs.AssemblySliceTrace
import Kernel.Proofs.FlowCertAssemblyUserIssue
import Kernel.Proofs.UserRunPrefix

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

open SlotModel.Schedule (modeAddr Parked)
variable {up : Bool} {srcIP srcSP : Addr} {S : Invariant}

structure Program (x : PlatformState) : Prop where
  b0 : userMappedByte x.cpu.external x.cpu.RIP.toNat 0xb8 0
  b1 : userMappedByte x.cpu.external (BitVec.add x.cpu.RIP 1#64).toNat 31 0
  b2 : userMappedByte x.cpu.external (BitVec.add x.cpu.RIP 2#64).toNat 0 0
  b3 : userMappedByte x.cpu.external (BitVec.add x.cpu.RIP 3#64).toNat 0 0
  b4 : userMappedByte x.cpu.external (BitVec.add x.cpu.RIP 4#64).toNat 0 0
  b5 : userMappedByte x.cpu.external (BitVec.add x.cpu.RIP 5#64).toNat 0x0f 0
  b6 : userMappedByte x.cpu.external (BitVec.add x.cpu.RIP 6#64).toNat 5 0

structure Launch (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x : PlatformState) (up : Bool)
    (srcIP srcSP entry sp : Addr) : Prop where
  first : Registry.FirstState (traceWith e sig b) i
  out : Registry.Returned w e sig b up srcIP srcSP (SysTransition.sanitize 2) i x
  device : if up then RunService.Managed e sig b 0 i x else RunService.Unused e sig b i x
  peer : Peer x entry sp
  mode : memLoad x.cpu.external (modeAddr 0) 32 = 0

abbrev callerPC (x : PlatformState) := BitVec.add x.cpu.RIP 7#64

structure Load (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x : PlatformState) (m : Nat) : Prop where
  before : RunNmi.UserPauses 0 w e sig i x m (traceWith e sig b m)
  edge : UserRun.Transition w e sig b m (traceWith e sig b m) 0
    (traceWith e sig b (m+1)) (obsWith e sig b m)
  next : UserRun.AtUser w sig (m+1) 0 (traceWith e sig b (m+1))
  number : regRax (traceWith e sig b (m+1)).cpu = 31

structure Request (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (up : Bool) (i : Nat) (x : PlatformState) (m j : Nat) : Prop where
  load : Load w e sig b i x m
  pauses : RunNmi.UserPauses 0 w e sig (m+1) (traceWith e sig b (m+1)) j (traceWith e sig b j)
  call : IssuedStops w e sig b up i x j 3 (callerPC x)

def Waiting (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x : PlatformState) (n : Nat) : Prop :=
  (∃ l, n < l ∧ l ≤ n+2 ∧ RunNmi.UserPauses 0 w e sig i x l (traceWith e sig b l)) ∨
    ∃ m, m ≤ n ∧ Load w e sig b i x m ∧
      ∃ l, n < l ∧ l ≤ n+2 ∧ RunNmi.UserPauses 0 w e sig (m+1)
        (traceWith e sig b (m+1)) l (traceWith e sig b l)

theorem request (src : User w e sig b i x 0) (cur : Here w e sig b i x)
    (init : Launch w e sig b i x up srcIP srcSP entry sp) (code : Program x) (lo : i ≤ n) :
    (UserTraceThrough w e sig b 0 i x n ∧ Waiting w e sig b i x n) ∨
      ∃ m j, j ≤ n ∧ Request w e sig b up i x m j := by
  have dev := firstDevice (up := up) init.device
  rcases src.cpu.firstRequestPrefix cur.boot cur.inv.1 src.system.tables init.first init.out
    init.device lo code.b0 code.b1 code.b2 code.b3 code.b4 code.b5 code.b6 with
    ⟨hist,waiting⟩ | ⟨m,j,bound,before,load,cpu,number,pauses,hist,issue,step,_,tables,d,prior,_⟩
  · refine .inl ⟨src.waitTrace cur dev hist waiting,?_⟩
    rcases waiting with wait | ⟨m,le,before,load,cpu,number,pause⟩
    · exact .inl wait
    · exact .inr ⟨m,le,⟨before,load,cpu,number⟩,pause⟩
  · exact .inr ⟨m,j,bound,⟨before,load,cpu,number⟩,pauses,
      src.requestStops (up := up) cur dev before load cpu number pauses hist issue step tables d prior⟩

theorem Request.indices (r : Request w e sig b up i x m j) :
    (∃ u, m = i+2*u) ∧ (∃ v, j = m+1+2*v) := by
  have count : ∀ {k u l v}, RunNmi.UserPauses 0 w e sig k u l v → ∃ p, l = k+2*p := by
    intro k u l v path
    induction path with
    | nil => exact ⟨0,by omega⟩
    | cons _ _ ih =>
      obtain ⟨p,h⟩ := ih
      exact ⟨p+1,by omega⟩
  exact ⟨count r.load.before,count r.pauses⟩

theorem userPrefix (path : UserTraceThrough w e sig b 0 i (traceWith e sig b i) n)
    (pre : History w e sig b i) (inv : ∀ t, t ≤ i → ExecutionInvariant w e sig b t (traceWith e sig b t)) :
    History w e sig b (n+1) ∧ ∀ t, t ≤ n+1 → ExecutionInvariant w e sig b t (traceWith e sig b t) := by
  refine ⟨pre.extendUser path.history,?_⟩
  intro t hi
  rcases Nat.le_total t i with early | later
  · exact inv t early
  · have h := (path.cuts t later hi).1.inv
    exact ⟨h.1,.inr h.2⟩

theorem Request.next (r : Request w e sig b up i x m j)
    (src : User w e sig b i x 0) (init : Launch w e sig b i x up srcIP srcSP entry sp) :
    ∃ cost, (cost = 202 ∨ cost = 215) ∧
      Resume.PlanCost e sig (Step w e sig b) (cost+240) (j+1) (traceWith e sig b (j+1))
        (Result w e sig b j 3 (callerPC x) entry sp cost) :=
  afterCall r.call.issued r.call.number src init.first init.out.state r.call.prior init.peer

theorem Request.parked (r : Request w e sig b up i a m j)
    (src : User w e sig b i a 0)
    (init : Launch w e sig b i a up srcIP srcSP entry sp)
    (back : Returned w e sig b j 3 (callerPC a) entry sp k x l y) :
    Parked 0 1 1 y.cpu.external := by
  have p := back.queued.pid
  have parked := (p.parked r.call.prior src.cpu init.mode).held back.pending.held
  unfold SlotModel.SysTransition.pidValue at parked
  rw [p.firstPid] at parked
  exact parked

end Slice
end Kernel.Proofs.Direct.Assembly
