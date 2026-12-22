import Harness.Proofs.HighMainReadJournalSpec
import Harness.Proofs.HighMainRejectWalkSpec
import Harness.Proofs.HighMainStable
import Harness.Proofs.ProcessServiceCalls
import Harness.Proofs.ProcessTransportHighSysObserveSpec
import Harness.Proofs.ProcessTransportHighSysQuietSpec
import Harness.Proofs.ProcessTransportHighSysReadSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open _root_.Harness.Proofs.ServiceObservable.OnlineHistory (TakenQuiet SentQuiet)
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

namespace ReadTrace

private structure Checks : Prop where
  walk : JournalWalk
  history : ServiceCalls
  calls : HighSys.BoundaryCalls
  stalled : HighSys.StoppedQuiet
  returned : HighSys.ReturnedQuiet
  recorded : HighSys.ReadTaken
  unchanged : HighSys.ReadSent
  taken : TakenQuiet
  sent : SentQuiet

private structure Span (r : KernelRun) (k i j : Nat) : Prop where
  quiet : JournalQuiet r (k+i) (k+j)
  sent : Pipes.sent r k j .reply = Pipes.sent r k i .reply

private def Cut (r : KernelRun) (k i n : Nat) : Prop :=
  JournalQuiet r (k+i) (k+n) ∧ WritePrefix r k i n Code.Failure.bytes

variable {r : KernelRun} {k i j m n : Nat} {s u : Slot.CPU} {p : Code.Port}

private theorem joinQuiet {a b c : Nat} (x : JournalQuiet r a b)
    (y : JournalQuiet r b c) : JournalQuiet r a c := by
  intro tick lo hi
  rcases Nat.lt_or_ge tick b with early | late
  · exact x tick lo early
  · exact y tick late hi

private theorem Span.join (x : Span r k i j) (y : Span r k j m) : Span r k i m :=
  ⟨joinQuiet x.quiet y.quiet,y.sent.trans x.sent⟩

private theorem Span.stop (x : Span r k i n) : Cut r k i n :=
  ⟨x.quiet,[],by rw [List.append_nil,x.sent],List.nil_prefix⟩

private theorem Span.before (x : Span r k i j) (y : Cut r k j n) : Cut r k i n := by
  obtain ⟨quiet,out,sent,part⟩ := y
  exact ⟨joinQuiet x.quiet quiet,out,by rw [sent,x.sent],part⟩

private theorem ordinarySpan (d : Checks) (run : Run r k (k+n))
    (site : Boundary r (k+i) s) (lo : i ≤ j) (hi : j ≤ n)
    (q : JournalQuiet r (k+i) (k+j)) (no : PostCalls r (k+i) (k+j)) :
    Span r k i j ∧ Pipes.taken r k j .request = Pipes.taken r k i .request := by
  obtain ⟨who,hist,_⟩ := run.view.pipes
  rw [Nat.add_sub_cancel_left] at hist
  refine ⟨⟨q,d.sent (r := r) run.horizon.kernel run.horizon.cov hist lo hi site.user ?_⟩,
    d.taken (r := r) run.horizon.kernel run.horizon.cov hist lo hi site.user no.noRead⟩
  intro tick start stop call
  have allowed := no tick start stop call
  constructor <;> intro bad <;> rw [bad] at allowed <;> revert allowed <;> decide

private theorem ordinary (d : Checks) (run : Run r k (k+n))
    (hi : k+i ≤ k+n) (site : Boundary r (k+i) s)
    (path : CertWalk s u) (target : JournalTarget u.RIP) :
    Cut r k i n ∨ ∃ j, i ≤ j ∧ k+j ≤ k+n ∧ Boundary r (k+j) u ∧
      Span r k i j ∧ Pipes.taken r k j .request = Pipes.taken r k i .request := by
  rcases d.walk run hi site path target with ⟨q,no⟩ | ⟨j,le,limit,last,q,no,_,_⟩
  · exact .inl (ordinarySpan d run site (by omega) (Nat.le_refl n) q no).1.stop
  exact .inr ⟨j,le,limit,last,ordinarySpan d run site le (by omega) q no⟩

private theorem nextTarget (p : Code.Port) (s : Slot.CPU) (len : Nat) :
    JournalTarget (pcAt (p.next s len)) := by
  unfold Code.Port.next
  split
  · cases p <;> decide
  · split <;> cases p <;> decide

private theorem transfer (d : Checks) (run : Run r k (k+n))
    (hi : k+i ≤ k+n) (site : Boundary r (k+i) s)
    (read : p.fd = 0) (step : ReadStep p s) :
    Cut r k i n ∨ ∃ m u a b bs, i < m ∧ k+m ≤ k+n ∧ Boundary r (k+m) u ∧
      Stable s u ∧ Code.Port.Result (physicalEnv r k (k+n)) p s a b u bs ∧
      Span r k i m ∧ Pipes.taken r k m .request = Pipes.taken r k i .request ++ bs := by
  obtain ⟨a,pre,req,_,post⟩ := step
  have target : JournalTarget a.RIP := by rw [pre.ip]; cases p <;> decide
  rcases ordinary d run hi site pre.walk target with cut | ⟨j,ij,limit,ready,before,prior⟩
  · exact .inl cut
  obtain ⟨ed,pin⟩ := run.pin
  have past := d.history pin run.horizon run.first run.view run.tls run.forms run.dispatch
    run.sends (Nat.le_add_right k j) limit ready.user
  rcases d.calls run.horizon run.first run.view (Nat.le_add_right k j) limit past ready req
      with stop | ⟨l,b,bs,back⟩
  · have last : Span r k j n :=
      ⟨d.stalled stop run.horizon req,d.unchanged run.horizon run.view ready.user
        (by omega) (Nat.le_refl n) req read (.inl stop)⟩
    exact .inl (before.join last).stop
  have jl := back.later
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ l by omega)
  have bound := back.bound
  have taken := d.recorded run.horizon run.first run.view ready.user req read back
  have call : Span r k j h :=
    ⟨d.returned back run.horizon req,d.unchanged run.horizon run.view ready.user
      (by omega) (by omega) req read (.inr ⟨b,bs,back⟩)⟩
  obtain ⟨u,tail,stable,result⟩ := post back.trap
  rcases ordinary d run bound back.here tail.walk (by rw [tail.ip]; exact nextTarget ..) with
    cut | ⟨m,hm,stop,last,after,held⟩
  · exact .inl ((before.join call).before cut)
  exact .inr ⟨m,u,a,b,bs,by omega,stop,last,stable,result,(before.join call).join after,
    by rw [held,taken,prior]⟩

private theorem fill (d : Checks) (run : Run r k (k+n)) (read : p.fd = 0)
    (I : Slot.CPU → Prop) (step : ∀ {v ys}, I v → Code.Prefix p v ys → ReadStep p v)
    (safe : ∀ {v}, I v → p.Safe v)
    (keep : ∀ {v a b u bs}, I v →
      Code.Port.Result (physicalEnv r k (k+n)) p v a b u bs →
      p.used v < (p.limit v).toNat → I u)
    (stop : ∀ {v a b u ys bs j}, I v → Code.Prefix p v ys →
      Code.Port.Result (physicalEnv r k (k+n)) p v a b u bs → bs.length = 0 →
      k+j ≤ k+n → Boundary r (k+j) u → Cut r k j n)
    {i : Nat} {s : Slot.CPU} {xs : Bytes} (hi : k+i ≤ k+n) (site : Boundary r (k+i) s)
    (inv : I s) (buf : Code.Prefix p s xs)
    (base : Bytes) (input : Pipes.taken r k i .request = base ++ xs) :
    Cut r k i n ∨ ∃ m v ys, i < m ∧ k+m ≤ k+n ∧ Boundary r (k+m) v ∧
      Span r k i m ∧ Stable s v ∧ I v ∧ At v p.done ∧ (p = .requestData → gpr v 13 = 1) ∧
      List.length ys = (p.limit v).toNat ∧ Resident v.external (p.base v) ys ∧
      Pipes.taken r k m .request = base ++ ys := by
  rcases transfer d run hi site read (step inv buf) with
    cut | ⟨j,u,a,b,bs,later,limit,back,stable,result,span,taken⟩
  · exact .inl cut
  by_cases empty : bs.length = 0
  · exact .inl (span.before (stop inv buf result empty limit back))
  have next := keep inv result buf.small
  have appended : Pipes.taken r k j .request = base ++ (xs ++ bs) := by
    rw [taken,input,List.append_assoc]
  by_cases more : (xs ++ bs).length < (p.limit s).toNat
  · have advanced := buf.more result empty read (safe inv) more
    rcases fill d run read I step safe keep stop limit back next advanced base appended with
      cut | ⟨m,v,ys,lt,stopAt,last,after,same,out⟩
    · exact .inl (span.before cut)
    exact .inr ⟨m,v,ys,Nat.lt_trans later lt,stopAt,last,span.join after,stable.trans same,out⟩
  obtain ⟨here,size,data⟩ := buf.done result empty read (safe inv) more
  exact .inr ⟨j,u,xs ++ bs,later,limit,back,span,stable,next,here,result.status,
    by rw [result.limit]; exact size,data,appended⟩
termination_by n - i
decreasing_by omega

private theorem cleaning (finish : JournalCleanup) (run : Run r k (k+n))
    {root : Slot.CPU} {rc : Nat} (hi : k+i ≤ k+n) (site : Boundary r (k+i) s)
    (exit : Code.Cleaning root s rc) : Cut r k i n := by
  obtain ⟨q,no⟩ := finish run hi site exit
  rw [Nat.add_sub_cancel_left] at no
  exact Span.stop ⟨q,no⟩

private theorem parsedTarget {root : Slot.CPU} {key : Option Bytes}
    {loop : Main.Loop} {len : Option Nat} (parsed : Code.Parsed root s key loop len) :
    JournalTarget s.RIP := by
  cases len with
  | none => rw [parsed.2.ip]; decide
  | some _ => rw [parsed.2.top.ip]; decide

end ReadTrace

open ReadTrace

theorem readJournal (walk : JournalWalk) (history : ServiceCalls)
    (calls : HighSys.BoundaryCalls) (stalled : HighSys.StoppedQuiet)
    (returned : HighSys.ReturnedQuiet) (recorded : HighSys.ReadTaken)
    (unchanged : HighSys.ReadSent) (taken : TakenQuiet) (sent : SentQuiet)
    (head : ReadHeader) (body : ReadBody) (dispatch : ReadDispatch) (stopped : ReadStopped)
    (cleanup : JournalCleanup) (invalid : JournalInvalid) : ReadJournal := by
  intro r k i t root s loop run hi site hdr buf
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ t by omega)
  rw [Nat.add_sub_cancel_left]
  have d : Checks := ⟨walk,history,calls,stalled,returned,recorded,unchanged,taken,sent⟩
  let H := fun v => Code.Header root v (Main.bootKey r k) loop
  have halt : ∀ {v a b u ys bs j}, H v → Code.Prefix .requestHead v ys →
      Code.Port.Result (physicalEnv r k (k+n)) .requestHead v a b u bs → bs.length = 0 →
      k+j ≤ k+n → Boundary r (k+j) u → Cut r k j n := by
    intro v a b u ys bs j h pre result empty limit back
    obtain ⟨w,path,exit⟩ := stopped h pre result empty
    rcases ordinary d run limit back path.walk (by rw [path.ip]; decide) with
      cut | ⟨l,_,stop,last,span,_⟩
    · exact cut
    exact span.before (cleaning cleanup run stop last exit)
  rcases fill d run (p := .requestHead) rfl H
      (fun h pre => head h pre) (fun h => h.ctx.base.readSafe)
      (fun h res lt => h.read res lt) halt hi site hdr buf
      (Pipes.taken r k i .request) (List.append_nil _).symm with
    cut | ⟨j,v,xs,later,limit,filled,pre,stable,h,here,_,size,data,consumed⟩
  · exact .inl cut
  obtain ⟨w,path,same,parsed⟩ := dispatch h here size data
  rcases ordinary d run limit filled path (parsedTarget parsed) with
    cut | ⟨m,le,bound,ready,after,held⟩
  · exact .inl (pre.before cut)
  have span := pre.join after
  cases eq : Main.parseHeader xs with
  | none =>
    rw [eq] at parsed
    have terminal := invalid run bound ready parsed.1 parsed.2
    rw [Nat.add_sub_cancel_left] at terminal
    exact .inl (span.before terminal)
  | some len =>
    rw [eq] at parsed
    let B := fun v => Code.Body root v (Main.bootKey r k) loop len
    rcases fill d run (p := .requestData) rfl B
        (fun h pre => body h pre) (fun h => h.safe) (fun h res lt => h.read res lt)
        (fun h pre res empty endAt back => cleaning cleanup run endAt back
          ((h.read res pre.small).ctx.cleanup (res.error empty).1 (n := 1) (res.status rfl)))
        bound ready parsed.1 parsed.2 (Pipes.taken r k m .request) (List.append_nil _).symm with
      cut | ⟨l,u,ys,lt,stop,last,finalSpan,persist,full,pc,status,length,bytes,append⟩
    · exact .inl (span.before cut)
    have size' : ys.length = len := length.trans full.len
    have valid : Main.parseHeader xs = some ys.length := by rw [size',eq]
    have all := span.join finalSpan
    refine .inr ⟨l,u,by omega,stop,last,(stable.trans same).trans persist,ys,?_,pc,bytes,
      status rfl,all.quiet,all.sent,?_⟩
    · rw [size']
      exact full
    · rw [append,held,consumed,List.append_assoc,(Main.validHeader valid).1]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
