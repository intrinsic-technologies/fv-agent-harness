import Harness.Proofs.ProcessWorkspaceInputs
import Harness.Proofs.Guarantees.ClosureLaunch
import Harness.Proofs.ProcessPinned
import Kernel.Proofs.PipeRetryPeers
import Kernel.Proofs.PipeRetryRows
import Kernel.Proofs.PipeRetrySuspendRead
import Kernel.Proofs.ProcessPipeCallFollow
import Kernel.Proofs.ProcessPipeCallProject
import Kernel.Proofs.ProcessPipeCallReadFrame
import Kernel.Proofs.ProcessPipeFreshProof
import Kernel.Proofs.ProcessPipeFreshReceipt

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.PageTable
open Kernel.Proofs.Direct
open Harness.Spec.Runtime

namespace Pipein
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot)
open Kernel.Proofs.Direct.ProcessPipeCall
open Kernel.Proofs.Direct.ProcessSwitch
open Kernel.Proofs.Direct.PipeRetry (Awaiting WaitingScans)
open Kernel.Proofs.Direct.RunGuardCold (ParkHandler ParkPrefix ParkedCaller)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c x : PlatformState} {s : TraceStates} {i : Fin 16} {u : Option (Fin 16)}
  {j l d t r first n len : Nat} {sp ret ip : Addr} {idle flag : Bool}

private abbrev ReadStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (a : PlatformState) (i : Fin 16) (len : Nat) : Check :=
  ReadCheck (i ≠ 0) (NonRow PhysKeep) (target a.cpu.external i a.cpu.GPR[2] len) w e sig

private theorem schedulerStep {y : PlatformState} {o : StepObs}
    (edge : ReadStep w e sig a i len t x y o) : HandlerCheck w e sig i false t x y o := by
  have wide : ∀ p v, target a.cpu.external i a.cpu.GPR[2] len p v →
      handlerStores w i false p v := by
    rintro p v ⟨_,_,hit⟩
    exact ⟨rfl,userByteAddress_in_slot hit⟩
  obtain ⟨⟨⟨hit,ctrl⟩,check⟩,skip⟩ := edge
  refine ⟨⟨⟨?_,ctrl⟩,check⟩,skip⟩
  cases hit with
  | pause irq => exact .pause irq
  | issue step live =>
    obtain ⟨bus,store,service⟩ := step.bus
    exact .issue ⟨step.ready,step.clear,step.site.logMono wide,step.ip,step.same,step.guard,
      bus,⟨store.uniform,store.allowed,
        fun p v mem off => wide p v (store.recorded p v mem off),store.raw⟩,service⟩ live

private theorem plan (he : EnvValid c6iMetalLayout e) (ready : SlotModel.HighCert.Ready w e a)
    (seg : Trap.Segments a) (caller : SysRead.Caller sp ret (view a)) (st : SysRead.Stack sp)
    (ctx : SysRead.Resident a.cpu.external i) (fs : SysRead.Files w a.cpu.external)
    (arg : (view a).regs[7] = Transport.proc .pinned i) (back : ret ≠ (view a).pc)
    (kc : Kernel.Proofs.Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ len, len ≤ SysRead.count (view a) ∧ ∃ cost, 0 < cost ∧
      Resume.PlanCost e sig (ReadStep w e sig a i len) cost t a (fun _ y =>
        SlotModel.HighCert.TrapResult (fun _ => False) w e a (SysRead.Post i sp ret (view a)) y ∧
        Kernel.Proofs.Direct.SysTransition.kernelCode y.cpu.CS) := by
  obtain ⟨len,le,cost,cert⟩ := SysRead.Suspended.body (C := i ≠ 0) ready.world id
    caller st ctx fs arg
  have pos : 0 < cost := by
    cases cost with
    | zero =>
      cases cert with
      | done post => exact absurd post.back.pc.symm back
    | succ => omega
  refine ⟨len,le,cost,pos,(followCodeXK (I := fun _ _ => True) (i := t)
    (ATrackC.trapCodeX (e := e) (sig := sig) cert) (Trap.handler (sig := sig) he)
    ready seg (.refl _) (.refl _) (targetSafe ready.world)
    Kernel.Proofs.Direct.HighCert.Policy.none trivial
    (fun p => TameKcR.pause p fun _ hp => PhysKeep.nmi hp.1) kc).weaken ?_⟩
  rintro _ _ ⟨⟨_,res⟩,code⟩
  exact ⟨res,code⟩

private abbrev ReadFrame (s : TraceStates) (i : Fin 16) (j l : Nat) :=
  ProcessView.Frame i (s j) (s l) (ProcessView.output (s j) i)

private theorem resultFrame (hw : valid w) (tree : UserState.Tree (s j).cpu.external i)
    (nr : ProcessView.nr s j = 0) (args : Arguments s j (view a))
    (pre : Frame (UserState.Reads i) (s j).cpu.external a.cpu.external)
    (st : SysRead.Stack sp) (le : len ≤ SysRead.count (view a))
    (path : Span e sig (ReadStep w e sig a i len) t a r c)
    (res : SlotModel.HighCert.TrapResult (fun _ => False) w e a
      (SysRead.Post i sp ret (view a)) c)
    (post : Frame (UserState.Reads i) c.cpu.external (s l).cpu.external) :
    ReadFrame s i j l := by
  obtain ⟨_,_,_,_,_,_,y,out,_,stable⟩ := res
  have fr := readMemory (u := s j) (a := a) (c := c) (z := s l)
    (va := a.cpu.GPR[2]) (n := len) (D := fun _ => False)
    (K := WithRx (TameKcR (i ≠ 0) (NonRow PhysKeep) e sig))
    hw tree pre st path out stable post
  refine ⟨fr.tables,fr.mappings,?_⟩
  intro p slot miss
  apply fr.bytes p slot
  rintro ⟨v,hv,mapped⟩
  apply miss
  unfold ProcessView.nr at nr
  simp only [ProcessView.output,nr]
  have ptr : a.cpu.GPR[2] = (s j).cpu.GPR[6] := args.ptr
  rw [ptr] at mapped
  unfold SysRead.count at le
  rw [args.len] at le
  exact ⟨v,Nat.lt_of_lt_of_le hv le,mapped⟩

local notation "run" => traceWith e sig b

private theorem retry (h : ParkHandler w e sig b u ret idle first n flag d x t a)
    (prev : ParkPrefix first n x.cpu.external)
    (wait : Awaiting w e sig b j (roundSlot first n) ip x)
    (jd : j < d) (tl : t ≤ l) (cov : CoveredPrefix e sig b l)
    (next : ProcessView.Next run (roundSlot first n) j l) (nr : ProcessView.nr run j = 0) :
    ReadFrame run (roundSlot first n) j l ∨
      ∃ q z, d < q ∧ q ≤ l ∧ Awaiting w e sig b j (roundSlot first n) ip z ∧
        ScanEnd w e sig b u ret q z := by
  have boot := h.facts.boot
  have sim := ProcessBoundary.replay (sig := sig) boot
  have elapsed := h.elapsed
  have user := (ProcessBoundary.visit boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  obtain ⟨_,num,args,_⟩ := PipeRetry.physicalArguments h jd wait.saved
  have zero : procWord (roundSlot first n) x.cpu.external 14 = 0 :=
    BitVec.eq_of_toNat_eq (num.trans nr)
  obtain ⟨ready,call,st,ctx,fs,arg⟩ := SlotModel.SysTransition.ParkHandler.readEntry h zero
  obtain ⟨len,le,cost,pos,body⟩ := plan (sig := sig) (t := t) boot.2.1 ready
    h.facts.segments call st ctx fs arg (by rw [call.pc]; decide) (parkCode h.facts)
  have lifted := PipeRetry.liftScalar (wr := false) h (num.trans nr) body
    (fun _ _ _ _ edge => schedulerStep edge) (fun _ _ out => out)
  obtain ⟨r,y,long,rl,path,_,back,fr,res,_⟩ := byUser lifted
    (fun edge => edge.2.1.1.kernel) h.facts.actual h.facts.covered tl user
  by_cases block : y.cpu.GPR[0] = kBlock
  · obtain ⟨q,z,rq,ql,_,again⟩ := wait.retryScan h prev back fr.blocked rl user
    rw [ite_eq_left block] at again
    exact .inr ⟨q,z,by omega,ql,again.2,again.1⟩
  obtain ⟨z,_,land,frames,_⟩ := wait.wakeChosen h prev back block (by omega) rl cov next
  have tree := (ProcessBoundary.ready boot (cov.mono (Nat.le_of_lt next.order))
    next.start).slot.image.slots (roundSlot first n)
  refine .inl (resultFrame boot.1 tree nr args ?_ st le
    (path.map fun _ _ _ _ _ step => step.1) res ?_)
  · rw [sim.state (cov.mono (Nat.le_of_lt next.order))]
    exact (wait.dispatch h).reads
  rw [sim.state cov,land.actual]
  exact frames.reads _

private theorem scan (peers : WaitingScans) (wait : Awaiting w e sig b j i ip x)
    (atScan : ScanEnd w e sig b u ret d x) (jd : j < d) (dl : d ≤ l)
    (cov : CoveredPrefix e sig b l) (next : ProcessView.Next run i j l)
    (nr : ProcessView.nr run j = 0)
    (stop : ProcessView.User (Kernel.Proofs.Checked.Execution.traceWith e sig b) l i) :
    ReadFrame run i j l ∨ PeerVisit e sig b (Awaiting w e sig b j i ip) d l := by
  suffices ∀ fuel : Nat, l < d + fuel →
      ReadFrame run i j l ∨ PeerVisit e sig b (Awaiting w e sig b j i ip) d l from
    this (l+1) (by omega)
  intro fuel
  induction fuel generalizing d x u ret with
  | zero => omega
  | succ fuel ih =>
    intro bound
    have more {q z u ret} (dq : d < q) (ql : q ≤ l) (old : Awaiting w e sig b j i ip z)
        (hit : ScanEnd w e sig b u ret q z) :
        ReadFrame run i j l ∨ PeerVisit e sig b (Awaiting w e sig b j i ip) d l := by
      rcases ih old hit (by omega) ql (by omega) with done | ⟨v,qv,vl,user,still⟩
      · exact .inl done
      exact .inr ⟨v,by omega,vl,user,still⟩
    rcases atScan with idle | ⟨idle,idx,n,flag,entry,prev⟩ | ⟨v,facts,word,pick⟩
    · obtain ⟨q,z,dq,ql,path,hit,fr⟩ := (scanIdle idle).byUser idle.actual idle.covered dl stop.1
      exact more dq ql (wait.scan idle.boot.1 path fr) hit
    · by_cases same : i = roundSlot idx n
      · subst i
        obtain ⟨_,_,dispatch⟩ := entry.handler
        obtain ⟨t,a,_,tl,_,_,_,h⟩ := byUser dispatch (fun step => step.1.kernel)
          entry.facts.actual entry.facts.covered dl stop.1
        rcases retry h prev wait jd tl cov next nr with done | ⟨q,z,dq,ql,old,hit⟩
        · exact .inl done
        exact more dq ql old hit
      obtain ⟨q,z,dq,ql,old,hit⟩ := PipeRetry.afterPeerRetry peers entry prev same wait dl stop.1
      exact more dq ql old hit
    have ne : i ≠ v := by
      intro eq
      subst v
      exact absurd (wait.saved.state.symm.trans word) (by decide)
    rcases peers.step wait stop dl ne facts pick word with visit | ⟨q,z,dq,ql,old,again,round⟩
    · exact .inr visit
    have park := again.parkFacts (fun _ no => nomatch no)
    obtain ⟨m,y,qm,ml,path,hit,fr⟩ := (scanRound park round).byUser
      again.actual again.covered (Nat.le_of_lt ql) stop.1
    exact more (by omega) ml (old.scan park.boot.1 path fr) hit

private theorem approach (peers : WaitingScans) (wait : Awaiting w e sig b j i ip x)
    (app : Approach w e sig b d x) (jd : j < d) (dl : d ≤ l)
    (cov : CoveredPrefix e sig b l) (next : ProcessView.Next run i j l)
    (nr : ProcessView.nr run j = 0)
    (stop : ProcessView.User (Kernel.Proofs.Checked.Execution.traceWith e sig b) l i) :
    ReadFrame run i j l ∨ PeerVisit e sig b (Awaiting w e sig b j i ip) d l := by
  obtain ⟨u,ret,facts,again | ⟨v,word,pick⟩⟩ := app
  · obtain ⟨q,z,dq,ql,path,hit,fr⟩ := again.byUser facts.actual facts.covered dl stop.1
    rcases scan peers (wait.scan facts.boot.1 path fr) hit (by omega) ql cov next nr stop
        with done | ⟨p,qp,pl,user,old⟩
    · exact .inl done
    exact .inr ⟨p,by omega,pl,user,old⟩
  exact scan peers wait (.inr (.inr ⟨v,facts,word,pick⟩)) jd dl cov next nr stop

private theorem parked (peers : WaitingScans) (park : ParkedCaller w e sig b i d x)
    (wait : Awaiting w e sig b j i ip x) (jd : j < d) (dl : d ≤ l)
    (cov : CoveredPrefix e sig b l) (next : ProcessView.Next run i j l)
    (nr : ProcessView.nr run j = 0) : ReadFrame run i j l := by
  have boot := park.scan.boot
  have sim := ProcessBoundary.replay (sig := sig) boot
  have stop := next.stop
  unfold ProcessView.User at stop
  rw [sim.state cov] at stop
  rcases approach peers wait (approachParked park) jd dl cov next nr stop with
      done | ⟨p,dp,pl,user,old⟩
  · exact done
  refine peerVisits (P := Awaiting w e sig b j i ip) boot (sim.covered.mp cov)
    pl user stop ?_ old (fun h src path ne => h.user src path ne) ?_
  · intro v pv vl
    have away := next.away v (by omega) vl
    unfold ProcessView.User at away
    rw [sim.state (cov.mono (Nat.le_of_lt vl))] at away
    exact away
  intro t v pt tl ne visit pending
  obtain ⟨q,z,tq,ql,held,app⟩ := peers.visit boot cov next (by omega) tl ne visit pending
  rcases approach peers held app (by omega) ql cov next nr stop with done | ⟨m,qm,ml,here,kept⟩
  · exact .inl done
  exact .inr ⟨m,by omega,ml,here,kept⟩

theorem readAtNext (cuts : ImageCuts) (boot : Booted pin w e b)
    (cov : CoveredPrefix e sig b l) (next : ProcessView.Next run i j l)
    (call : ProcessView.Call pin run i j) (nr : ProcessView.nr run j = 0) :
    ProcessView.Frame i (run j) (run l) (ProcessView.output (run j) i) := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have atJ := sim.state (cov.mono (Nat.le_of_lt next.order))
  have num : (regRax (Kernel.Proofs.Checked.Execution.traceWith e sig b j).cpu).toNat =
      ProcessView.scalar false := by
    unfold ProcessView.nr at nr
    rw [atJ] at nr
    exact nr
  obtain ⟨entry,_,ip,issued⟩ := ProcessBoundary.issued boot (cov.mono next.order) call
  rcases freshDispatch sim cov issued next.order num with ⟨t,jt,tl,_,route⟩ | pending
  case inr => exact (pending.1 next.stop.1).elim
  have input := route.input entry issued num
  have src := input.source
  simp only [Bool.false_eq_true,ite_false] at src
  obtain ⟨caller,st,ctx,fs,arg,back⟩ := src
  obtain ⟨len,le,cost,pos,body⟩ := plan (sig := sig) (t := t) boot.2.1 input.ready
    input.seg caller st ctx fs arg (fun eq => back (eq.trans caller.pc)) input.code
  have check : ∀ v a c o, ReadStep w e sig (run t) i len v a c o →
      CodeCheck (fun _ => False) (handlerStores w i false) w e sig
        (TameKcR (i ≠ 0) (NonRow PhysKeep) e sig) v a c o :=
    fun _ _ _ _ edge => CodeCheck.dropRx (schedulerStep edge)
  have paired := freshPair (wr := false) (@SlotModel.SysTransition.PipeEffects.pairedRows _)
    route entry body check
  rcases freshUntil sim cov tl rfl paired (fun step => (check _ _ _ _ step.1).control.1.priv.1)
      with ⟨r,lo,rl,path,out⟩ | pending
  case inr => exact (pending.1 next.stop.1).elim
  obtain ⟨reply,blocked⟩ := freshFinish route entry issued num check path out
  rcases freshTail sim entry issued cov (freshEligible num) reply (by omega) rl blocked with
      ⟨d,x,rd,dl,_,result⟩ | pending
  case inr => exact (pending.1 next.stop.1).elim
  rcases result with ⟨_,park,wait,_⟩ | ⟨_,ready,wait⟩
  · exact parked (PipeRetry.waitingScans cuts) park wait (by omega) dl cov next nr
  have returned := freshAttemptReturn cuts.answerReturns wait ready (by omega) rd dl cov next
  have tree := (ProcessBoundary.ready boot (cov.mono (Nat.le_of_lt next.order))
    next.start).slot.image.slots i
  have pre := route.reads entry issued i
  obtain ⟨_,_,_,ent,_,_,_,_,_,_,_,fresh,hd,mt⟩ := route
  have args := freshArguments (a := run t) ent.origin fresh hd mt
  refine resultFrame boot.1 tree nr ?_ ?_ st le
    (path.map fun _ _ _ _ _ step => step.1) out.1 returned.post
  · constructor <;> rw [atJ]
    · exact args.fd
    · exact args.ptr
    exact args.len
  rw [atJ]
  exact pre

end Pipein

theorem nonFileReadFrame : AfterStart fun r k n =>
    ∀ i j l, k ≤ j → l ≤ k+n → ProcessView.Next r.state i j l →
      ProcessView.Call large r.state i j → ProcessView.Registers r.state j l →
      ¬ ProcessView.Files.Number (r.state j) i → ProcessView.nr r.state j = 0 →
      ProcessView.Frame i (r.state j) (r.state l) (ProcessView.output (r.state j) i) := by
  intro r _ _ k n _ cov i j l _ hi next call _ _ nr
  have boot : Booted pin r.world r.env r.initial := by
    rw [pin_eq_pinned]
    exact r.boot
  have issued : ProcessView.Call pin r.state i j := by
    rw [pin_eq_pinned]
    exact call
  exact Pipein.readAtNext Harness.Proofs.Headline.closeLaunchAtBoot.1 boot
    (cov.mono hi) next issued nr

end Harness.Proofs.ProcessWorkspace.StartView
