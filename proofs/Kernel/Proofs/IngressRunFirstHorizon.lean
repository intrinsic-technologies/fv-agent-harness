import Kernel.Proofs.IngressRunFirstTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (Program Request Launch ReturnedAt callerPC)
open RunGuardCold (FirstStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i k j l m n : Nat} {up : Bool}

theorem prefixReached (hb : Booted pin w e b)
    (p : Assembly.Slice.Prefix w e sig b l) (hi : k ≤ l)
    (ctrl : RunControl (traceWith e sig b k)) :
    Reached Assembly.ExecutionInvariant w e sig b k (traceWith e sig b k) := by
  have inv := p.inv k hi
  have cfg := inv.1.fold (fun _ z => z.nic.cfg = b.nic.cfg) rfl
    (fun _ _ _ _ prev edge _ => edge.timing.2.2.1.trans prev)
  have fr := inv.1.fold (fun _ z => Frame (Fixed w) b.cpu.external z.cpu.external)
    (.refl _) (fun _ _ _ _ prev _ tick => prev.trans tick.frame)
  exact ⟨hb,(inv.1.traced (b₀ := b) rfl covered_zero).1,rfl,inv,
    ⟨fr,ctrl.text,ctrl.masked⟩,cfg⟩

theorem FirstTick.kernel (hb : Booted pin w e b)
    (chosen : Assembly.Chosen FirstStop w e sig b i (traceWith e sig b i))
    (r : Request w e sig b up i (traceWith e sig b i) m j)
    (p : Assembly.Slice.Prefix w e sig b l)
    (path : Span e sig (Assembly.Tick w e sig b) (j+1) (traceWith e sig b (j+1)) l
      (traceWith e sig b l)) (lo : j < k) (hi : k < l) : FirstTick w e sig b k := by
  have ticks := (path.traced (b₀ := b) rfl r.call.issued.covered).2.2
  have tick := ticks k lo hi
  have here := prefixReached hb p (Nat.le_of_lt hi) tick.control
  have edge := (p.history.read hi).2.1
  obtain ⟨slots,_,active⟩ := FirstStop.atIssue chosen r.call.prior
  have step := issuedStep r.call.issued r.call.number slots active lo
    (fun t fromCall bound => (ticks t fromCall (Nat.lt_of_le_of_lt bound hi)).kernel)
  dsimp only at step
  have replay : MacLog.Replays e (raiseSignal (sig k) (traceWith e sig b k)) := by
    rcases step with dispatch | change | fresh
    · exact dispatch.replays
    · exact change.check.replays hb.2.1
    · exact fresh.checked.replays
  refine ⟨here,edge,?_,fun pre p hp =>
    SlotModel.HighCert.replayPresent edge replay p (pre p hp),?_⟩
  · intro user
    rw [tick.kernel] at user
    contradiction
  intro rx y ctx pre
  exact step.elim (ctx.dispatchTick pre) (ctx.visitTick pre)

def FirstExit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i l : Nat) : Prop :=
  let s := traceWith e sig b
  i+444 ≤ l ∧ Reached Assembly.ExecutionInvariant w e sig b l (s l) ∧
    ∃ up m j entry stack, Request w e sig b up i (s i) m j ∧
      ReturnedAt w e sig b up j (callerPC (s i)) entry stack l (s l)

theorem firstHorizon (hb : Booted pin w e b)
    (start : Assembly.Startup FirstStop w e sig b)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) i)
    (code : Program (traceWith e sig b i)) (lo : i ≤ n) :
    ∃ l, i < l ∧ l ≤ n+1 ∧ (l = n+1 ∨ FirstExit w e sig b i l) ∧
      ∀ k, i ≤ k → k < l → FirstTick w e sig b k := by
  obtain ⟨cur,chosen,h,inv⟩ := Assembly.Slice.fromStartup hb start first
  obtain ⟨up,ip,rsp,entry,sp,init⟩ := Assembly.Slice.launchOfFirst chosen.2
  rcases Assembly.Slice.request chosen.1 cur init code lo with ⟨trace,wait⟩ | ⟨m,j,bound,r⟩
  · exact ⟨n+1,Nat.lt_succ_of_le lo,Nat.le_refl _,.inl rfl,
      fun _ low high => FirstTick.waiting trace wait first low (Nat.le_of_lt_succ high)⟩
  obtain ⟨hist,full⟩ := Assembly.Slice.userPrefix r.call.trace h inv
  obtain ⟨_,_,l,after,hi,p,path,last⟩ := r.window chosen.1 cur init code ⟨hist,full⟩ bound
  have prev := r.call.le
  refine ⟨l,by omega,hi,?_,?_⟩
  · rcases last with stop | done
    · exact .inl stop
    refine .inr ⟨?_,prefixReached hb p (Nat.le_refl _) done.arrived.finish.1,
      up,m,j,entry,sp,r,done⟩
    obtain ⟨⟨u,hm⟩,⟨v,hj⟩⟩ := r.indices
    obtain ⟨_,_,minD,minS,_⟩ := done
    omega
  intro k low high
  rcases Nat.lt_or_ge j k with later | before
  · exact FirstTick.kernel hb chosen r p path later high
  exact FirstTick.request r first low before

end Kernel.Proofs.Direct.RunIngress
