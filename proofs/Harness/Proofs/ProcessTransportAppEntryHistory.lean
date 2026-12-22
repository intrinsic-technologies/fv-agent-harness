import Harness.Proofs.ProcessTransportAppEntryTraceArena
import Harness.Proofs.ProcessAppSendLow

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline (mbedReturn serviceUser)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (TlsPending serviceUser_iff)
open _root_.Harness.Proofs.SpecBridge.ServiceSecurity (setupOpOfProof)
open _root_.Harness.Proofs.ProcessScrub (ProtectedThrough)
open _root_.Harness.Proofs.Headline.Transport (Socket Reach)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

namespace Config

private inductive Phase where
  | initial | configured | named | registered

private def record (phase : Phase) : Secure.SetupOp → Phase
  | .setup => .configured
  | .hostname => match phase with
    | .configured => .named
    | _ => .initial
  | .bio => match phase with
    | .named => .registered
    | _ => .initial
  | _ => .initial

private def Returned (r : KernelRun) (k a b : Nat) (op : Secure.SetupOp) : Prop :=
  InLibrary r k a (a+1) (setupOpOfProof op).fn ∧
  ¬ CallbackSite (Kernel.Spec.Machine.stackTop (slotCpu r (a+1))) ∧
  TlsPending r a (b-1) ∧ mbedReturn (slotCpu r (a+1)) (slotCpu r b) ∧
  serviceUser r b = true ∧ (setupOpOfProof op).success (slotCpu r b)

private def Recorded (r : KernelRun) (k n : Nat) : Phase → Prop
  | .initial => True
  | .configured => ∃ a b, k ≤ a ∧ a+1 < b ∧ b ≤ n ∧ Returned r k a b .setup ∧ CleanLow r b n
  | .named => ∃ a b, k ≤ a ∧ a+1 < b ∧ b ≤ n ∧ Returned r k a b .setup ∧ BeforeBio r k b n
  | .registered => ActiveSetup r k n

variable {r : KernelRun} {k t i n l m : Nat} {s u : Slot.CPU}

private theorem carry {phase : Phase} (prior : Recorded r k n phase)
    (le : n ≤ m) (clean : CleanLow r n m) : Recorded r k m phase := by
  cases phase with
  | initial => exact True.intro
  | configured =>
    obtain ⟨a,b,ka,ab,bn,first,low⟩ := prior
    exact ⟨a,b,ka,ab,Nat.le_trans bn le,first,low.join clean⟩
  | named =>
    obtain ⟨a,b,ka,ab,bn,first,h,q,bh,hq,qn,low,entry,outer,pending,back,user,region,gap,src⟩ :=
      prior
    exact ⟨a,b,ka,ab,Nat.le_trans bn le,first,h,q,bh,hq,Nat.le_trans qn le,low,
      entry,outer,pending,back,user,region,gap.join clean,src⟩
  | registered =>
    exact ActiveSetup.advance prior le (NoReset.low clean)

private theorem recordCall {op : Secure.SetupOp} {phase : Phase}
    (arena : ArenaBefore r k m) (prior : Recorded r k l phase)
    (lt : l+1 < m) (call : Returned r k l m op)
    (region : ∀ x, l < x → x < m → serviceUser r x = true → CallbackSite (slotCpu r x).RIP)
    (src : (slotCpu r l).RIP ≠ pcAt 0x90) :
    Recorded r k m (record phase op) := by
  cases op
  case setup => exact ⟨l,m,call.1.lo,lt,Nat.le_refl _,call,CleanLow.empty⟩
  case hostname =>
    cases phase
    case configured =>
      obtain ⟨a,b,ka,ab,bl,first,low⟩ := prior
      obtain ⟨entry,outer,pending,back,user,_⟩ := call
      exact ⟨a,b,ka,ab,Nat.le_trans bl (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self l) lt)),
        first,l,m,bl,lt,Nat.le_refl _,low,entry,outer,pending,back,user,region,CleanLow.empty,src⟩
    all_goals exact True.intro
  case bio =>
    cases phase
    case named =>
      obtain ⟨a,b,ka,ab,bl,first,gap⟩ := prior
      obtain ⟨entered,setupOuter,live,ret,atRet,success⟩ := first
      obtain ⟨entry,outer,pending,back,user,_⟩ := call
      exact ⟨arena,a,b,l,m,ka,ab,bl,Nat.lt_trans (Nat.lt_succ_self l) lt,Nat.le_refl _,
        entered,setupOuter,live,ret,atRet,success,entry,outer,gap,m,lt,Nat.le_refl _,
        pending,back,user,region,NoReset.empty,src⟩
    all_goals exact True.intro
  all_goals exact True.intro

private theorem endClear (walk : AppSend.Unchanged s u) (start : s.RIP ≠ pcAt 0x90) :
    u.RIP ≠ pcAt 0x90 := by
  induction walk with
  | nil => exact start
  | cons _ _ target _ ih => exact ih target.1.2

private theorem cleanTrace (run : ServiceTrace.Run r k t) (path : LocalPath s u)
    (h : TraceVisit r k t i n s) (low : s.RIP.toNat < 0x100004c6e)
    (clear : s.RIP ≠ pcAt 0x90) :
    TraceCut r k t i ∨ ∃ m, n ≤ m ∧ TraceVisit r k t i m u ∧
      u.RIP.toNat < 0x100004c6e ∧ u.RIP ≠ pcAt 0x90 ∧ CleanLow r n m := by
  induction path generalizing n with
  | nil => exact .inr ⟨n,Nat.le_refl _,h,low,clear,CleanLow.empty⟩
  | read path dest =>
    rcases AppSend.lowPath run h.lo h.hi h.atTick low clear path with
      ⟨steps,last⟩ | ⟨m,le,hi,steps,here,gap⟩
    · exact .inl ⟨h.extend steps,last⟩
    exact .inr ⟨m,le,h.next le hi steps here,dest,endClear path clear,gap⟩
  | versions edge write _ dest =>
    rcases AppSend.lowStep run h.lo h.hi h.atTick edge low clear write (protectedAt dest)
      (fun {_} _ b => TlsEntrySp.Observation.offset b dest) with
      ⟨steps,last⟩ | ⟨m,le,hi,steps,_,_,_,_,here,gap⟩
    · exact .inl ⟨h.extend steps,last⟩
    exact .inr ⟨m,le,h.next le hi steps here,by rw [dest]; decide,by rw [dest]; decide,gap⟩
  | join _ _ left right =>
    rcases left h low clear with done | ⟨q,le,mid,small,miss,first⟩
    · exact .inl done
    rcases right mid small miss with done | ⟨m,hi,last,dest,lastMiss,second⟩
    · exact .inl done
    exact .inr ⟨m,Nat.le_trans le hi,last,dest,lastMiss,first.join second⟩

private theorem returnClear {j : Nat} (ip : u.RIP = pcAt j)
    (lo : 0x13d4 ≤ j) (hi : j ≤ 0x1519) : u.RIP ≠ pcAt 0x90 := by
  intro eq
  have e := congrArg BitVec.toNat (ip.symm.trans eq)
  change (BitVec.ofNat 64 0x100000000 + BitVec.ofNat 64 j).toNat = 0x100000090 at e
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat] at e
  omega

private def recordedRules (i : Nat) (run : ServiceTrace.Run r k t)
    (key : Main.bootKey r k ≠ none) {cfg : FilterConfig} {z : Socket}
    (reach : Reach cfg z)
    (offline : TlsTraceOffline) (initPath : Init.SequenceThrough) : Rules where
  visit n s := TraceVisit r k t i n s ∧ stackPtr s = 0x103fef930 ∧
    s.RIP.toNat < 0x100004c6e ∧ s.RIP ≠ pcAt 0x90 ∧ ArenaBefore r k n ∧ PostHistory r k n
  halt := TraceCut r k t i
  history n m ops :=
    (∀ phase, Recorded r k n phase → Recorded r k m (ops.foldl record phase)) ∧
    Forward r k n m ops
  prior n ops := BeforeCall r k n ops
  advance h prior := h.2.advance prior
  beforeStart := by
    intro n l m _ _ h
    exact ⟨fun _ _ => h.1 .initial True.intro,Forward.localOrder⟩
  append := by
    intro n l m ops more _ _ left right
    refine ⟨?_,left.2.join right.2⟩
    intro phase prior
    rw [List.foldl_append]
    exact right.1 _ (left.1 phase prior)
  walk := by
    rintro n a b ⟨h,sp,low,clear,arena,post⟩ seg
    rcases cleanTrace run seg.trace h low clear with done | ⟨m,le,last,dest,miss,gap⟩
    · exact .inl done
    exact .inr ⟨m,le,⟨last,seg.saved.sp.trans sp,dest,miss,arena.mono le,post.low le gap⟩,
      (fun _ prior => carry prior le gap),Forward.low le (serviceUser_iff.mpr last.atTick.user) gap⟩
  init := by
    rintro n a ⟨h,sp,_,_,arena,_⟩ p
    rcases initPath run key h.lo h.hi h.atTick p sp with
      ⟨steps,last⟩ | ⟨m,le,hi,steps,u,here,stage⟩
    · exact .inl ⟨h.extend steps,last⟩
    have origin := Origin.ofStage (Nat.le_trans h.lo le) stage here
    exact .inr ⟨m,u,le,⟨h.next le hi steps here,stage.sp.trans sp,
      lowReturn stage.state.rip (by decide),by rw [stage.state.rip]; decide,arena.mono le,
      origin.history⟩,
      stage.state,stage.toSaved,stage.same,(fun _ _ => True.intro),Forward.initializers⟩
  invoke := by
    rintro n a b src j op ⟨link,sp,low,clear,arena,post⟩ p call step args allowed source lo hi site ready
    have target : ProtectedTarget b := protectedAt call.rip (by cases op <;> decide)
    rcases AppSend.lowStepPrefix run link.lo link.hi link.atTick step low clear
        (privatePush p.toPoint call) target (fun nl retries before after =>
          callObservation (op := op) p call allowed site sp run.first (arena.mono nl)
            ((Forward.low (k := k) nl (serviceUser_iff.mpr before.user) retries).advance
              (more := [op]) ready)
            (post.low nl retries) clear before after) with
      ⟨steps,last⟩ | ⟨q,le,endAt,steps,l,nl,eq,before,after,gap⟩
    · exact .inl ⟨link.extend steps,last⟩
    subst q
    have mid := link.next le endAt steps after
    have invoked := inside (op := op) run key (Nat.le_trans link.lo nl) p call args allowed source lo hi before after
    have outer := (sampled (op := op) p call allowed args lo hi after).2
    have mapped := (p.toPoint.push call).1.mapped
    rcases offline run endAt after reach invoked outer (directFacts allowed).2.2.2 mapped with
      ⟨more,last⟩ | ⟨m,later,bound,more,u,lt,here,same,back,pending,returned,region⟩
    · exact .inl ⟨mid.extend more,last⟩
    obtain ⟨ret,keep,d,transport⟩ := restore (op := op) p call allowed same back
    have retries : CleanLow r n l := fun x nx xl => gap x nx (Nat.lt_succ_of_lt xl)
    have miss : (slotCpu r l).RIP ≠ pcAt 0x90 := by rw [before.projection.rip]; exact clear
    have user := serviceUser_iff.mpr here.user
    have prefixStep := Forward.low (k := k) nl (serviceUser_iff.mpr before.user) retries
    have ran : Forward r k n m [op] := prefixStep.join
      (Forward.call (op := op) lt invoked outer pending returned user region miss)
    have latest : PostHistory r k m := (ran.advance (more := []) ready).history
    refine .inr ⟨m,u,Nat.le_trans le later,⟨mid.next later bound more here,d.sp.trans sp,
      lowReturn ret.rip hi,returnClear ret.rip lo hi,arena.mono (Nat.le_trans le later),latest⟩,
      ret,keep,d,transport,?_⟩
    intro ok
    refine ⟨?_,ran⟩
    intro phase prior
    exact recordCall (op := op) (arena.mono (Nat.le_trans le later)) (carry prior nl retries) lt
      ⟨invoked,outer,pending,returned,user,sampledSuccess here allowed ok⟩ region miss

end Config

theorem startThroughHistory (advance : ProtectedThrough) (clock : ServiceTrace.ClockThrough)
    (wall : WallTimeThrough) (walk : AppSend.RegularPath) (one : AppSend.RegularStep)
    (offline : TlsTraceOffline) (initPath : Init.SequenceThrough) : StartThroughHistory := by
  intro r k t i z s run ki it here reach key point mac access room sp
  have depth : Secure.globalEnd + 408 ≤ (stackPtr s).toNat := by rw [sp]; decide
  have timer := traceClockRules i run advance clock
  rcases opening timer (TraceVisit.beginVisit ki it here) point mac access room with
    done | ⟨l,a,value,_,mid,same,entry⟩
  · exact .inl done
  have wallAt : WallRule r k t (TraceVisit r k t i) (TraceCut r k t i) (stackPtr a) := by
    rw [stackAfter sp entry.dist]
    exact traceWallRule i run wall
  rcases checkTime timer wallAt mid entry.point with done | ⟨n,b,_,ready,out⟩
  · exact .inl done
  rcases out with early | enabled
  · have handoff := early.handoff entry same depth
    have unchanged := (entry.flags.then early.saved.flags).byte (a := Secure.startedAddr)
      (.inr (.inr rfl))
    refine .inr ⟨n,ready.first,ready.hi,ready.regular,b,ready.atTick,reach,handoff,
      stackAfter sp handoff.dist,?_,?_,?_⟩
    · intro ip
      exact False.elim ((by decide : pcAt 0x1604 ≠ pcAt 0x1519) (early.point.rip.symm.trans ip))
    all_goals
      intro initial marked
      exact False.elim (initial (unchanged.symm.trans marked))
  have pos := enabled.sp.trans (stackAfter sp entry.dist)
  rcases Config.traceArena run key reach walk one offline initPath ready enabled.point pos with
    done | ⟨j,v,after,base,delta,kept,installed,origin⟩
  · exact .inl done
  let rules := Config.recordedRules i run key reach offline initPath
  have start : rules.visit j v :=
    ⟨after,delta.sp.trans pos,Config.lowReturn base.rip (by decide),
      by rw [base.rip]; decide,installed,origin.history⟩
  have valid : Config.ReadyFor rules j [.crypto,.defaults,.r1,.r4,.auth,.chain,.rng,
      .protocols,.setup,.hostname,.bio] :=
    Config.readyAfterInit origin
  rcases Config.afterInit rules base start valid with
    done | ⟨m,u,_,⟨last,usp,_,_,arena,post⟩,saved,transport,result⟩
  · exact .inl done
  have handoff := enabled.handoff entry same depth (delta.join saved) (kept.trans transport)
    (result.imp_right fun success => success.1)
  refine .inr ⟨m,last.first,last.hi,last.regular,u,last.atTick,reach,handoff,usp,?_,
    (fun _ _ => arena),fun _ _ => post⟩
  intro ip
  rcases result with failed | ⟨_,history,_⟩
  · exact False.elim ((by decide : pcAt 0x1604 ≠ pcAt 0x1519) (failed.rip.symm.trans ip))
  exact history.1 .initial True.intro

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
