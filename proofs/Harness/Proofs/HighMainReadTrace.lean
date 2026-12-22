import Harness.Proofs.HighMainReadProtectedSpec
import Harness.Proofs.HighMainProtectedSpec
import Harness.Proofs.ProcessServiceCallsLive
import Harness.Proofs.ProcessTlsEntrySpEdges
import Harness.Proofs.ProcessTransportHighSysProtectedSpec
import Harness.Proofs.ProcessTransportHighSysStageSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace

open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open _root_.Harness.Proofs.ProcessScrub (ProtectedThrough)
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open HighMain (Stable ProtectedReadDispatch ProtectedReadStopped ReadIssues)
open AppWalk (Resting)
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

namespace ReadLoop

private structure Checks : Prop where
  ordinary : ProtectedThrough
  move : HighSys.ProtectedMove
  pipe : HighSys.PipeStage

variable {r : KernelRun} {k t i : Nat} {z : Socket} {s u : Slot.CPU} {p : Code.Port}
  {Q : Nat → Prop}

private theorem walk (d : Checks) (run : Run r k t) (live : Live r k t i s)
    (path : ProtectedWalk s u) (stable : Stable s u)
    (endpoint : ∀ {j}, Boundary r (j+1) u → TlsEntrySp.Observation r j)
    (next : ∀ j, i ≤ j → Live r k t j u → Stage r k t j Q) : Stage r k t i Q := by
  apply regularBind (d.ordinary run.horizon run.view run.forms path live.lo live.hi live.here endpoint)
  intro j lo hi steps last
  exact next j lo (live.transport lo hi steps last (stable.scratch live.scratch))

private theorem nextLow (p : Code.Port) (s : Slot.CPU) (n : Nat) :
    p.next s n < 0x4c6e := by
  unfold Code.Port.next
  split
  · cases p <;> decide
  · split <;> cases p <;> decide

private theorem parsedEdge {root : Slot.CPU} {key : Option Bytes} {loop : Main.Loop}
    {len : Option Nat} (parsed : Code.Parsed root u key loop len)
    (dest : Boundary r (i+1) u) : TlsEntrySp.Observation r i := by
  cases len with
  | none => exact TlsEntrySp.Observation.offset dest parsed.2.ip
  | some _ => exact TlsEntrySp.Observation.offset dest parsed.2.top.ip

private theorem transfer (d : Checks) (run : Run r k t) (live : Live r k t i s)
    {xs : Bytes} (buf : Code.Prefix p s xs) (read : p.fd = 0)
    (ready : p.ready s) (safe : p.Safe s) (low : 0x100de7db0 ≤ (p.base s).toNat)
    (issue : ∀ {a}, At a p.site → Code.Port.Args p s a → HighSys.Request p a ∧ Destinations a) :
    Stage r k t i fun j => i < j ∧ ∃ u a b bs, Live r k t j u ∧ Stable s u ∧
      Code.Port.Result (physicalEnv r k t) p s a b u bs := by
  obtain ⟨a,pre,args,post⟩ := d.move buf.top ready buf.small
  refine walk d run live pre.safe (Stable.ofMem pre.mem)
    (fun dest => TlsEntrySp.Observation.offset dest pre.ip (by cases p <;> decide)) ?_
  intro j ij atCall
  obtain ⟨start,lo,lt,page,prior⟩ := atCall.launch
  have notFailure : p ≠ .failure := by
    intro eq
    subst p
    exact (by decide : Code.Port.failure.fd ≠ 0) read
  obtain ⟨req,dest⟩ := issue pre.toCertPath.toAt args
  have stage := d.pipe run atCall.toVisit req dest args safe buf.small
    (fun _ => Nat.le_trans (by decide : 0x100160390 ≤ 0x100de7db0) low)
    (fun eq => (notFailure eq).elim) ⟨start,lo,lt,page,fun _ => prior⟩
  refine Through.bind stage ?_
  rintro l jl bound _ ⟨b,bs,back,keep⟩
  obtain ⟨v,tail,result⟩ := post back.trap
  have stable : Stable s v := by
    apply Stable.above result.change
    have span := safe.1
    have small := buf.small
    rw [History.Machine.addr (p.base s) (p.used s) (by omega)]
    omega
  have saved : Stable s b := stable.trans (Stable.ofMem tail.mem.symm)
  have returned : Live r k t l b :=
    ⟨⟨Nat.le_trans atCall.lo jl,bound,back.here,back.history,saved.scratch live.scratch⟩,
      start,lo,Nat.lt_of_lt_of_le lt jl,page,keep start prior⟩
  refine walk d run returned tail.safe (Stable.ofMem tail.mem)
    (fun dest => TlsEntrySp.Observation.offset dest tail.ip (nextLow p s bs.length)) ?_
  intro m lm last
  have later := back.later
  exact .inr ⟨m,Nat.le_refl _,last.hi,During.empty,by omega,v,a,b,bs,last,stable,result⟩

private theorem fill (d : Checks) (run : Run r k t) (read : p.fd = 0)
    (I : Slot.CPU → Prop) (ready : ∀ {v}, I v → p.ready v)
    (safe : ∀ {v}, I v → p.Safe v) (low : ∀ {v}, I v → 0x100de7db0 ≤ (p.base v).toNat)
    (issue : ∀ {v ys a}, I v → Code.Prefix p v ys → At a p.site →
      Code.Port.Args p v a → HighSys.Request p a ∧ Destinations a)
    (keep : ∀ {v a b w bs}, I v →
      Code.Port.Result (physicalEnv r k t) p v a b w bs → p.used v < (p.limit v).toNat → I w)
    (stop : ∀ {v a b w ys bs j}, I v → Code.Prefix p v ys →
      Code.Port.Result (physicalEnv r k t) p v a b w bs → bs.length = 0 →
      Live r k t j w → Terminal r k t j)
    {xs : Bytes} (live : Live r k t i s) (rest : Resting r k z s)
    (inv : I s) (buf : Code.Prefix p s xs)
    (done : ∀ {j v} {ys : Bytes}, i < j → Live r k t j v → Resting r k z v →
      I v → At v p.done → (p = .requestData → gpr v 13 = 1) →
      ys.length = (p.limit v).toNat → Resident v.external (p.base v) ys →
      Stage r k t j Q) : Stage r k t i Q := by
  suffices ∀ fuel : Nat, t - i < fuel → Stage r k t i Q from this _ (Nat.lt_succ_self _)
  intro fuel
  induction fuel generalizing i s xs with
  | zero =>
    intro bound
    omega
  | succ fuel ih =>
    intro bound
    refine Through.bind (transfer d run live buf read (ready inv) (safe inv) (low inv)
      (fun site args => issue inv buf site args)) ?_
    rintro j _ hi _ ⟨later,v,a,b,bs,back,stable,result⟩
    by_cases empty : bs.length = 0
    · exact Terminal.finish (stop inv buf result empty back)
    have next := keep inv result buf.small
    by_cases more : (xs ++ bs).length < (p.limit s).toNat
    · have advanced := buf.more result empty read (safe inv) more
      refine ih back (stable.rest rest) next advanced ?_ (by omega)
      intro l w ys jl
      exact done (ys := ys) (Nat.lt_trans later jl)
    obtain ⟨here,size,data⟩ := buf.done result empty read (safe inv) more
    exact done (ys := xs ++ bs) later back (stable.rest rest) next here result.status
      (by rw [result.limit]; exact size) data

private theorem clean (cleanup : Cleanup) (run : Run r k t) (live : Live r k t i s)
    {root : Slot.CPU} {rc : Nat} (exit : Code.Cleaning root s rc) : Terminal r k t i := by
  obtain ⟨a,lo,lt,page,_⟩ := live.launch
  exact cleanup run live.toVisit ⟨a,lo,lt,page⟩ exit

end ReadLoop

open ReadLoop

theorem read (ordinary : ProtectedThrough) (move : HighSys.ProtectedMove)
    (pipe : HighSys.PipeStage) (issues : ReadIssues) (dispatch : ProtectedReadDispatch)
    (stopped : ProtectedReadStopped) (cleanup : Cleanup) (invalid : Invalid) : Read := by
  intro r k t i z root s loop run live rest hdr buf
  have d : Checks := ⟨ordinary,move,pipe⟩
  let H := fun v => Code.Header root v (Main.bootKey r k) loop
  have headerLow : ∀ {v}, H v → 0x100de7db0 ≤ (Code.Port.requestHead.base v).toNat := by
    intro v h
    have addr : (Code.Port.requestHead.base v).toNat = (X86Proofs.stackPtr v).toNat + 34 :=
      h.ctx.base.header
    have stack := h.ctx.stack
    omega
  have halt : ∀ {v a b w ys bs j}, H v → Code.Prefix .requestHead v ys →
      Code.Port.Result (physicalEnv r k t) .requestHead v a b w bs → bs.length = 0 →
      Live r k t j w → Terminal r k t j := by
    intro v a b w ys bs j h pre result empty back
    obtain ⟨u,path,mem,exit⟩ := stopped h pre result empty
    exact walk d run back path (Stable.ofMem mem)
      (fun dest => TlsEntrySp.Observation.offset dest exit.here.ip)
      fun _ _ last => clean cleanup run last exit
  refine fill d run (p := .requestHead) rfl H (fun _ => True.intro)
    (fun h => h.ctx.base.readSafe) headerLow (fun h pre atSite arg =>
      issues.header h pre atSite arg) (fun h res lt => h.read res lt) halt live rest hdr buf ?_
  intro j v xs later filled idle h here _ size data
  obtain ⟨w,path,same,parsed⟩ := dispatch h here size data
  have stable : Stable v w := fun x hx => same x (by omega)
  refine walk d run filled path stable (fun dest => parsedEdge parsed dest) ?_
  intro l jl ready
  cases eq : Main.parseHeader xs with
  | none =>
    rw [eq] at parsed
    exact Terminal.finish (invalid run ready parsed.1 parsed.2)
  | some len =>
    rw [eq] at parsed
    let B := fun v => Code.Body root v (Main.bootKey r k) loop len
    have bodyLow : ∀ {u}, B u → 0x100de7db0 ≤ (Code.Port.requestData.base u).toNat := by
      intro u body
      change 0x100de7db0 ≤ (gpr u 15).toNat
      rw [body.query]
      exact Nat.le_refl _
    refine fill d run (p := .requestData) rfl B (fun h => h.cap) (fun h => h.safe) bodyLow
      (fun h pre atSite arg => issues.body h pre atSite arg) (fun h res lt => h.read res lt)
      (fun h pre res empty back => clean cleanup run back
        ((h.read res pre.small).ctx.cleanup (res.error empty).1 (n := 1) (res.status rfl)))
      ready (stable.rest idle) parsed.1 parsed.2 ?_
    intro m u ys lt last resting full pc status length bytes
    have size' := length.trans full.len
    exact .inr ⟨m,Nat.le_refl _,last.hi,During.empty,by omega,u,ys,last,resting,
      by rw [size']; exact full,pc,bytes,status rfl⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
