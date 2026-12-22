import Harness.Proofs.HighMainWriteReceipt
import Harness.Proofs.HighMainWriteLoop
import Harness.Proofs.HighMainRejectWalkSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain.Write

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (CodePort)
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

structure Inputs : Prop where
  walk : JournalWalk
  move : HighSys.Move
  request : PortRequest
  history : ServiceCalls
  calls : HighSys.BoundaryCalls
  writes : HighSys.Writes
  stopped : HighSys.StoppedQuiet
  returned : HighSys.ReturnedQuiet
  noRead : HighSys.WriteQuiet

def Partial (r : KernelRun) (k n m : Nat) (p : Code.Port) (xs : Bytes) : Prop :=
  ∃ out, Receipt r k n m out ∧ out <+: xs ∧
    (p = .replyHead → out ≠ [] → HeaderArrival r k n (k+m))

variable {r : KernelRun} {k n i m t : Nat} {s a : Slot.CPU}
    {p : Code.Port} {xs bs : Bytes}

theorem extendArrival (h : HeaderArrival r k n i) (le : i ≤ m) :
    HeaderArrival r k n m := by
  obtain ⟨e,lo,hi,arrival,prior⟩ := h
  exact ⟨e,lo,Nat.lt_of_lt_of_le hi le,arrival,prior⟩

theorem beforeArrival (h : HeaderArrival r k i t)
    (before : Receipt r k n i []) (le : n ≤ i) : HeaderArrival r k n t := by
  obtain ⟨e,lo,hi,arrival,prior⟩ := h
  exact ⟨e,by omega,hi,arrival,prior.trans before.unchanged⟩

private theorem produceArrival (top : At s p.top) (site : At a p.site)
    (le : n ≤ i) (saved : Receipt r k n i [])
    (stuck : n = i → s = a)
    (arrive : n < i → ∀ off, a.RIP = pcAt off → serviceArrival r (k+i-1) off = true)
    (head : p = .replyHead) :
    HeaderArrival r k n (k+i) := by
  subst p
  have later : n < i := by
    refine Nat.lt_of_le_of_ne le (fun eq => ?_)
    have ne : pcAt Code.Port.replyHead.top ≠ pcAt Code.Port.replyHead.site := by decide
    exact ne (top.ip.symm.trans ((congrArg (·.RIP) (stuck eq)).trans site.ip))
  exact ⟨k+i-1,by omega,by omega,arrive later CodePort.replyHead.site site.ip,
    by rw [show k+i-1+1-k = i by omega]; exact saved.unchanged⟩

private theorem resumeTarget (s : Slot.CPU) (p : Code.Port) (n : Nat) :
    JournalTarget (pcAt (p.next s n)) := by
  unfold Code.Port.next
  split
  · cases p <;> decide
  · split <;> cases p <;> decide

theorem iteration (inputs : Inputs) (run : Run r k t)
    (bound : k+n ≤ t) (src : Boundary r (k+n) s)
    (wr : p.fd = 1) (here : At s p.top) (ready : p.ready s)
    (lt : p.used s < (p.limit s).toNat) (area : Slot.Area (p.base s) (p.limit s).toNat)
    (size : xs.length + p.used s = (p.limit s).toNat)
    (data : Resident s.external (bump (p.base s) (p.used s)) xs) :
    Partial r k n (t-k) p xs ∨
      ∃ m u a b bs, n < m ∧ k+m ≤ t ∧ Boundary r (k+m) u ∧
        Code.Port.Result (physicalEnv r k t) p s a b u bs ∧ Receipt r k n m bs ∧
        (p = .replyHead → HeaderArrival r k n (k+m)) := by
  obtain ⟨a,path,args,post⟩ := inputs.move here ready lt
  have req := inputs.request path.toAt args lt area
    (fun read => absurd (wr.symm.trans read) (by decide))
  have target : JournalTarget a.RIP := by rw [path.ip]; cases p <;> decide
  rcases inputs.walk run bound src path.walk target with
    ⟨quiet,calls⟩ | ⟨i,le,hi,site,quiet,calls,stuck,arrive⟩
  · exact .inl ⟨[],Receipt.cut inputs.writes run src bound quiet calls,
      List.nil_prefix,fun _ bad => (bad rfl).elim⟩
  have before := Receipt.path inputs.writes run src le hi quiet calls
  have first := produceArrival here path.toAt le before stuck arrive
  obtain ⟨ed,pin⟩ := run.pin
  have history := inputs.history pin run.horizon run.first run.view run.tls run.forms
    run.dispatch run.sends (Nat.le_add_right _ _) hi site.user
  rcases inputs.calls run.horizon run.first run.view (Nat.le_add_right _ _) hi history site req with
    stopped | ⟨l,b,bs,ret⟩
  · have contents : Resident a.external (gpr a 6) xs := by
      rw [args.address,path.mem]; exact data
    have fits : (gpr a 2).toNat ≤ xs.length := by
      rw [args.count,BitVec.toNat_ofNat]
      have rem : p.want s ≤ (p.limit s).toNat - p.used s := Nat.min_le_left _ _
      exact Nat.le_trans (Nat.mod_le _ _) (by omega)
    obtain ⟨out,observed,pre⟩ := Receipt.stopped inputs.writes inputs.stopped inputs.noRead
      run site req wr stopped contents fits
    exact .inl ⟨out,before.emptyLeft observed,pre,
      fun head _ => extendArrival (first head) (by omega)⟩
  have later := ret.later
  have upper := ret.bound
  have offset : k+(l-k) = l := by omega
  have back : HighSys.Returned r k (k+i) t (k+(l-k)) p a b bs := by rw [offset]; exact ret
  have issued := before.emptyLeft
    (Receipt.returned inputs.writes inputs.returned inputs.noRead run site req wr back)
  obtain ⟨u,after,result⟩ := post ret.trap
  have dst : JournalTarget u.RIP := by rw [after.ip]; exact resumeTarget _ _ _
  rcases inputs.walk run back.bound back.here after.walk dst with
    ⟨last,noCalls⟩ | ⟨m,step,lastBound,resultAt,last,noCalls,_⟩
  · have sent := (result.write wr size data).1
    have pre : bs <+: xs := ⟨xs.drop bs.length,
      (congrArg (· ++ xs.drop bs.length) sent).trans (List.take_append_drop _ _)⟩
    exact .inl ⟨bs,issued.emptyRight (Receipt.cut inputs.writes run back.here back.bound last noCalls),
      pre,fun head _ => extendArrival (first head) (by omega)⟩
  exact .inr ⟨m,u,a,b,bs,by omega,lastBound,resultAt,result,
    issued.emptyRight (Receipt.path inputs.writes run back.here step lastBound last noCalls),
    fun head => extendArrival (first head) (by omega)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain.Write
