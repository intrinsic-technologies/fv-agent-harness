import Harness.Proofs.ProcessTransportProtectedOutcome
import Harness.Proofs.ProcessTransportTracePush
import Harness.Proofs.ProcessTransportTraceTransmit

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.ProcessScrub (CertQuiet)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k i t d j : Nat} {root s : Slot.CPU}
    {cfg : FilterConfig} {vs : List CoreTransfer.Word} {f : ByteArray}

private theorem checkThrough (advanceSteps : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    (run : ServiceTrace.Run r k t) (ki : k ≤ i) (it : i ≤ t) (before : Boundary r i s)
    (q : TxFrame root s 0x6d6 d vs f) (v : TxProgress root s cfg)
    (room : Launch.Machine.srcEnd + 152 ≤ (stackPtr root).toNat) :
    Runs r k i t (stackPtr root).toNat fun l =>
      ∃ u, Boundary r l u ∧ TxProgress root u cfg ∧
        (TxFrame root u 0x6e4 d vs f ∨ TxFrame root u 0x751 d vs f) := by
  have first : s.RIP ≠ pcAt 0x1a82 := by rw [q.frame.rip]; decide
  rcases checkFrame (physicalEnv r k t) q room with
      ⟨u,path,mem,qu⟩ | ⟨x,y,a,path,req,low,upper,back⟩
  · rcases follow advanceSteps quiet run ki it before path first (by rw [qu.frame.rip]; decide) with
        cut | ⟨l,il,lt,steps,last⟩
    · exact .inl cut
    exact .inr ⟨l,il,lt,steps,u,last,v.scratch q (.still mem),.inl qu⟩
  refine Runs.bind
    (follow advanceSteps quiet run ki it before path first (by rw [req.request.pos.ip]; decide)) ?_
  intro l il lt _ atCall
  refine Runs.bind (clockSite run req low upper (Nat.le_trans ki il) lt atCall) ?_
  rintro m lm mt _ ⟨_,b,value,atReply,sys,reply⟩
  obtain ⟨u,rest,qu,change⟩ := back b value sys reply
  rcases follow advanceSteps quiet run (by omega) mt atReply rest (by rw [reply.ip]; decide)
      (by rw [qu.frame.rip]; split <;> decide) with cut | ⟨e,me,et,steps,last⟩
  · exact .inl cut
  refine .inr ⟨e,me,et,steps,u,last,v.scratch q change,?_⟩
  cases test : txAllowed s value <;> rw [test] at qu
  · exact .inr qu
  · exact .inl qu

private theorem attemptThrough (advanceSteps : ServiceTrace.AdvanceThrough) (quiet : CertQuiet) (run : ServiceTrace.Run r k t)
    (ki : k ≤ i) (it : i ≤ t) (before : Boundary r i s)
    (q : TxFrame root s 0x6e4 d vs f) (v : TxProgress root s cfg)
    (room : Launch.Machine.srcEnd + 152 ≤ (stackPtr root).toNat) :
    Runs r k i t (stackPtr root).toNat fun l =>
      i < l ∧ ∃ u, Boundary r l u ∧ TxProgress root u cfg ∧
        (TxFrame root u 0x722 d vs f ∨ TxFrame root u 0x709 d vs f ∨
          TxFrame root u 0x6d6 d vs f) := by
  obtain ⟨a,path,issue⟩ := txIssue (n := d+6) q.frame (by have := q.sp; omega)
  obtain ⟨pos,num,_,_,_⟩ := issue.packet q.wire
  refine Runs.bind (follow advanceSteps quiet run ki it before
    (path.mono (larger := (stackPtr root).toNat) (by have := q.sp; omega))
    (by rw [q.frame.rip]; decide) (by rw [pos.ip]; decide)) ?_
  intro l il lt _ atCall
  refine Runs.bind (transmit (top := (stackPtr root).toNat) run (Nat.le_trans ki il) lt atCall pos num
    (by have := issue.depth; have := q.sp; omega)) ?_
  rintro m lm mt _ ⟨strict,b,atReply,sys,ready,ip,sp,kept,mem⟩
  obtain ⟨u,rest,qu,_,change,_⟩ := attempt q issue sys ready ip sp kept mem
  unfold txTarget at qu
  have dest : u.RIP.toNat < 0x100004c6e := by
    rw [qu.frame.rip]
    split
    · decide
    · split <;> decide
  rcases follow advanceSteps quiet run (by omega) mt atReply
      (rest.mono (larger := (stackPtr root).toNat) (by have := q.sp; omega)) (by rw [ip]; decide) dest with
      cut | ⟨e,me,et,steps,last⟩
  · exact .inl cut
  refine .inr ⟨e,me,et,steps,by omega,u,last,v.scratch q change,?_⟩
  by_cases full : gpr b 0 = gpr a 6
  · rw [ite_eq_left full] at qu
    exact .inl qu
  rw [ite_eq_right full] at qu
  by_cases again : (dword s 3).toNat < 1000000 ∧ gpr b 0 = -11
  · rw [ite_eq_left again] at qu
    exact .inr (.inr qu)
  · rw [ite_eq_right again] at qu
    exact .inr (.inl qu)

private theorem exitThrough {ok : Bool} (advanceSteps : ServiceTrace.AdvanceThrough) (quiet : CertQuiet) (run : ServiceTrace.Run r k t)
    (ki : k ≤ i) (it : i ≤ t) (before : Boundary r i s) (first : s.RIP ≠ pcAt 0x1a82)
    (limit : (pcAt j).toNat < 0x100004c6e)
    (result : ∃ u, Track (stackPtr root).toNat s u ∧ SendResult root u j vs cfg ok) :
    Runs r k i t (stackPtr root).toNat fun l =>
      ∃ u, ∃ success : Bool, Boundary r l u ∧ SendResult root u j vs cfg success := by
  obtain ⟨u,path,out⟩ := result
  rcases follow advanceSteps quiet run ki it before path first (by rw [out.frame.rip]; exact limit) with
      cut | ⟨l,il,lt,steps,last⟩
  · exact .inl cut
  exact .inr ⟨l,il,lt,steps,u,ok,last,out⟩

theorem retryThrough (advanceSteps : ServiceTrace.AdvanceThrough) (quiet : CertQuiet)
    (run : ServiceTrace.Run r k t) (ki : k ≤ i) (it : i ≤ t) (before : Boundary r i s)
    (q : TxFrame root s 0x6d6 d (pcAt j :: vs) f) (v : TxProgress root s cfg)
    (limit : (pcAt j).toNat < 0x100004c6e) (safe : SafeReturn (pcAt j))
    (target : ProtectedOffset j) (room : Launch.Machine.srcEnd + 152 ≤ (stackPtr root).toNat) :
    Runs r k i t (stackPtr root).toNat fun l =>
      ∃ u, ∃ ok : Bool, Boundary r l u ∧ SendResult root u j vs cfg ok := by
  have small : (pcAt j).toNat < 0x100100000 := Nat.lt_trans limit (by decide)
  suffices go : ∀ fuel m, k ≤ m → m ≤ t → t < m + fuel → ∀ x : Slot.CPU,
      Boundary r m x → TxFrame root x 0x6d6 d (pcAt j :: vs) f → TxProgress root x cfg →
      Runs r k m t (stackPtr root).toNat fun l =>
        ∃ u, ∃ ok : Bool, Boundary r l u ∧ SendResult root u j vs cfg ok from
    go (t+1) i ki it (by omega) s before q v
  intro fuel
  induction fuel with
  | zero => intro m _ _ bound; omega
  | succ fuel ih =>
    intro m km mt bound x atX frame progress
    refine Runs.bind (checkThrough advanceSteps quiet run km mt atX frame progress room) ?_
    rintro l ml lt _ ⟨a,atA,va,ready | expired⟩
    · refine Runs.bind (attemptThrough advanceSteps quiet run (by omega) lt atA ready va room) ?_
      rintro e le et _ ⟨more,b,atB,vb,done | refused | again⟩
      · exact exitThrough advanceSteps quiet run (by omega) et atB (by rw [done.frame.rip]; decide)
          limit (sentFrame vb done small safe target)
      · exact exitThrough advanceSteps quiet run (by omega) et atB (by rw [refused.frame.rip]; decide)
          limit (failedFrame vb refused (.inl rfl) small safe target)
      · exact ih e (by omega) et (by omega) b atB again vb
    · exact exitThrough advanceSteps quiet run (by omega) lt atA (by rw [expired.frame.rip]; decide)
        limit (failedFrame va expired (.inr rfl) small safe target)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SendTrace
