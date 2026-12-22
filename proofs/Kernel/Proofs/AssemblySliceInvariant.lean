import Kernel.Proofs.AssemblySliceRoute
import Kernel.Proofs.UserRunRequestPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold (FirstStop)
open Direct.Schedule (procTF)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y : PlatformState} {i j k l m n : Nat} {Z : Resume.Post}
  {up : Bool} {srcIP srcSP ip entry sp : Addr}

structure Prefix (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (l : Nat) : Prop where
  history : History w e sig b l
  inv : ∀ t, t ≤ l → ExecutionInvariant w e sig b t (traceWith e sig b t)

theorem tickPrefix (atI : traceWith e sig b i = a)
    (pre : History w e sig b i) (inv : ∀ t, t < i → ExecutionInvariant w e sig b t (traceWith e sig b t))
    (seg : Segment w e sig b i a Z)
    (user : ∀ {t z}, Z t z → ∃ u, User w e sig b t z u)
    (path : Span e sig (Tick w e sig b) i a l (traceWith e sig b l)) :
    Prefix w e sig b l := by
  subst a
  have cov := (pre.traced (b₀ := b) rfl covered_zero).1
  have checks := (path.traced (b₀ := b) rfl cov).2.2
  have noExit : ∀ t, i ≤ t → t < l → ¬ Z t (traceWith e sig b t) := by
    intro t lo hi out
    obtain ⟨_,u⟩ := user out
    have bad := (checks t lo hi).kernel.symm.trans u.cpu.ready.slot.user.cpl
    contradiction
  have hist : History w e sig b l :=
    pre.trans (path.map fun _ _ _ _ _ h => ⟨h.step,h.replay⟩)
  refine ⟨hist,?_⟩
  intro t hi
  rcases Nat.lt_or_ge t i with lt | lo
  · exact inv t lt
  have span := (seg.plan.traceThrough (b₀ := b) rfl cov lo
    (fun r h lt _ => noExit r h (Nat.lt_of_lt_of_le lt hi))).2.1
  have run := pre.map (Q := RunEdge w e sig) (fun _ _ _ _ _ h => h.run)
  refine ⟨run.trans (span.map fun _ _ _ _ _ h => h.step),.inr ?_⟩
  by_cases done : Z t (traceWith e sig b t)
  · obtain ⟨_,u⟩ := user done
    exact .stop (.user u)
  refine .during seg ⟨rfl,lo,?_⟩ rfl
  intro r low high
  rcases Nat.lt_or_eq_of_le high with lt | rfl
  · exact noExit r low (Nat.lt_of_lt_of_le lt hi)
  · exact done

theorem Request.directPlan (r : Request w e sig b up i a m j)
    (src : User w e sig b i a 0) (cur : Here w e sig b i a)
    (init : Launch w e sig b i a up srcIP srcSP entry sp) (code : Program a) :
    DirectDispatch w e sig b j (callerPC a) ∧
    Resume.PlanCost e sig (Tick w e sig b) 442 (j+1) (traceWith e sig b (j+1))
      (ReturnedAt w e sig b up j (callerPC a) entry sp) := by
  obtain ⟨nr,direct⟩ := UserRun.firstDispatch src cur init.out (firstDevice (up := up) init.device)
    code.b0 code.b1 code.b2 code.b3 code.b4 r.load.before r.pauses r.call.issued
  have own := (UserRun.UserEdge.fpuOwner r.call.prior src.cpu).trans init.peer.owned
  have ctx := UserRun.UserEdge.savedContext r.call.prior src.cpu init.peer.context
  have mode := (UserRun.UserEdge.mode r.call.prior src.cpu 0).trans init.mode
  have run := (UserRun.UserEdge.firstTasks r.call.prior src.cpu init.first init.out.state).2
  exact ⟨direct,returnPlan cur.boot r.call.issued direct nr r.call.caller r.call.device
    ⟨own,ctx,init.peer.ipLow,init.peer.spLow⟩ mode run⟩

def Window (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (up : Bool) (j : Nat) (ip entry sp : Addr) (n : Nat) : Prop :=
  let s := traceWith e sig b
  DirectDispatch w e sig b j ip ∧
    Resume.PlanCost e sig (Tick w e sig b) 442 (j+1) (s (j+1))
      (ReturnedAt w e sig b up j ip entry sp) ∧
    ∃ l, j+1 ≤ l ∧ l ≤ n+1 ∧ Prefix w e sig b l ∧
      Span e sig (Tick w e sig b) (j+1) (s (j+1)) l (s l) ∧
      (l = n+1 ∨ ReturnedAt w e sig b up j ip entry sp l (s l))

theorem Request.window (r : Request w e sig b up i a m j)
    (src : User w e sig b i a 0) (cur : Here w e sig b i a)
    (init : Launch w e sig b i a up srcIP srcSP entry sp) (code : Program a)
    (p : Prefix w e sig b (j+1)) (bound : j ≤ n) :
    Window w e sig b up j (callerPC a) entry sp n := by
  obtain ⟨direct,plan⟩ := r.directPlan src cur init code
  have seg : Segment w e sig b (j+1) (traceWith e sig b (j+1))
      (ReturnedAt w e sig b up j (callerPC a) entry sp) :=
    ⟨plan.toPrefix,fun h => h.arrived.finish⟩
  have cov := (p.history.traced (b₀ := b) rfl covered_zero).1
  obtain ⟨l,lo,hi,last,_,path,_⟩ :=
    seg.plan.traceBound (b₀ := b) rfl cov (Nat.succ_le_succ bound)
  exact ⟨direct,plan,l,lo,hi,tickPrefix rfl p.history
    (fun t lt => p.inv t (Nat.le_of_lt lt)) seg (fun h => ⟨1,h.arrived.ready.1⟩) path,path,last⟩

def Observation (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (n : Nat) : Prop :=
  let s := traceWith e sig b
  (Prefix w e sig b (n+1) ∧ Span e sig (Tick w e sig b) 0 b (n+1) (s (n+1))) ∨
    ∃ i ≤ n, Kernel.Proofs.Checked.FirstUser s i ∧ Chosen FirstStop w e sig b i (s i) ∧ Prefix w e sig b i ∧
      ∃ up srcIP srcSP entry sp, Launch w e sig b i (s i) up srcIP srcSP entry sp ∧
        (Program (s i) →
          (UserTraceThrough w e sig b 0 i (s i) n ∧ Waiting w e sig b i (s i) n ∧
            Prefix w e sig b (n+1)) ∨
          ∃ m j, j ≤ n ∧ Request w e sig b up i (s i) m j ∧
            Window w e sig b up j (callerPC (s i)) entry sp n)

theorem invariant (hb : Booted pin w e b) (boot : Startup FirstStop w e sig b) (n : Nat) :
    Observation w e sig b n := by
  rcases FirstStop.prefixAt boot n with ⟨i,lo,first,_,_⟩ | ⟨_,_,path⟩
  · obtain ⟨cur,choice,h,inv⟩ := fromStartup hb boot first
    obtain ⟨up,ip,rsp,entry,sp,init⟩ := launchOfFirst choice.2
    refine .inr ⟨i,lo,first,choice,⟨h,inv⟩,up,ip,rsp,entry,sp,init,?_⟩
    intro code
    rcases request choice.1 cur init code lo with ⟨tr,wait⟩ | ⟨m,j,bound,r⟩
    · obtain ⟨hist,full⟩ := userPrefix tr h inv
      exact .inl ⟨tr,wait,hist,full⟩
    obtain ⟨hist,full⟩ := userPrefix r.call.trace h inv
    exact .inr ⟨m,j,bound,r,r.window choice.1 cur init code ⟨hist,full⟩ bound⟩
  · have seg : Segment w e sig b 0 b (Chosen FirstStop w e sig b) :=
      ⟨boot,fun h => ⟨h.control,.user h.1⟩⟩
    exact .inl ⟨tickPrefix rfl (.zero _ _) (fun t lt => (Nat.not_lt_zero t lt).elim)
      seg (fun h => ⟨0,h.1⟩) path,path⟩

end Kernel.Proofs.Direct.Assembly.Slice
