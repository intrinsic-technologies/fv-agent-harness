import Harness.Proofs.ProcessTlsEntrySpEdges
import Harness.Proofs.ProcessTransportAppEntryTrace
import Harness.Proofs.ProcessTransportAppEntryTurn
import Harness.Proofs.ProcessTransportAppEntryEarly
import Harness.Proofs.ProcessScrubPhysicalSpec
import Harness.Proofs.ProcessServiceCallsClockProof
import Harness.Proofs.ProcessScrubClean
import Harness.Proofs.ProcessScrubQuiet
import Harness.Proofs.HighMainBootProtectReturn
import Harness.Proofs.ServiceWallTimeTrace

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall ProtectedThrough protectedCleanThrough certQuiet)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure TraceVisit (r : KernelRun) (k t i n : Nat) (s : Slot.CPU) : Prop where
  lo : k ≤ n
  first : i ≤ n
  hi : n ≤ t
  atTick : Boundary r n s
  regular : ServiceTrace.During (Regular r k t) i n

def TraceCut (r : KernelRun) (k t i : Nat) : Prop :=
  ServiceTrace.During (Regular r k t) i t ∧ ¬ AtCall r t

variable {r : KernelRun} {k t i n : Nat} {s u : Slot.CPU}

theorem TraceVisit.beginVisit (lo : k ≤ i) (hi : i ≤ t) (h : Boundary r i s) :
    TraceVisit r k t i i s :=
  ⟨lo,Nat.le_refl _,hi,h,fun _ _ _ => by omega⟩

theorem TraceVisit.extend {m : Nat} (h : TraceVisit r k t i n s)
    (steps : ServiceTrace.During (Regular r k t) n m) :
    ServiceTrace.During (Regular r k t) i m := by
  intro j lo hi
  by_cases lt : j < n
  · exact h.regular j lo lt
  exact steps j (Nat.le_of_not_lt lt) hi

theorem TraceVisit.next {m : Nat} (h : TraceVisit r k t i n s)
    (le : n ≤ m) (hi : m ≤ t) (steps : ServiceTrace.During (Regular r k t) n m)
    (here : Boundary r m u) : TraceVisit r k t i m u :=
  ⟨Nat.le_trans h.lo le,Nat.le_trans h.first le,hi,here,h.extend steps⟩

theorem TraceVisit.walk (h : TraceVisit r k t i n s) (run : ServiceTrace.Run r k t)
    (advance : ProtectedThrough) (path : ProtectedWalk s u)
    (low : u.RIP.toNat < 0x100004c6e) :
    TraceCut r k t i ∨ ∃ m, n ≤ m ∧ TraceVisit r k t i m u := by
  rcases advance run.horizon run.view run.forms path h.lo h.hi h.atTick
    (fun {_} dest => TlsEntrySp.Observation.low dest low) with
    ⟨steps,last⟩ | ⟨m,le,hi,steps,here⟩
  · exact .inl ⟨h.extend steps,last⟩
  exact .inr ⟨m,le,h.next le hi steps here⟩

theorem traceClockRules (i : Nat) (run : ServiceTrace.Run r k t)
    (advance : ProtectedThrough) (clock : ServiceTrace.ClockThrough) :
    ClockRules r k t (TraceVisit r k t i) (TraceCut r k t i) Nat.le := by
  refine ⟨fun a b => Nat.le_trans a b,?_,?_⟩
  · intro n a b link path target
    rcases link.walk run advance path target.2 with done | ⟨m,le,next⟩
    · exact .inl done
    exact .inr ⟨m,le,next,le⟩
  · intro n src j d a x vs link frame call enter target safe _ final ordinary high
    obtain ⟨p,req,pre⟩ := HighMain.BootTime.callProtected (n := d) frame call enter high
    rcases link.walk run advance pre (by rw [req.request.pos.ip]; decide) with done | ⟨l,le,mid⟩
    · exact .inl done
    rcases clock run req high mid.lo mid.hi mid.atTick with
      ⟨steps,last⟩ | ⟨q,lq,hi,steps,lt,b,value,here,edge,resp⟩
    · exact .inl ⟨mid.extend steps,last⟩
    have resumed := mid.next lq hi steps here
    obtain ⟨u,back,tail⟩ := HighMain.BootTime.backProtected (env := physicalEnv r k t)
      req frame edge resp target safe ordinary
    rcases resumed.walk run advance tail (by rw [back.frame.rip]; exact final.2)
      with done | ⟨m,later,last⟩
    · exact .inl done
    exact .inr ⟨m,p,b,u,value,Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le lt later),last,
      Nat.le_trans le (Nat.le_trans lq later),req.toClockCall,resp,back.toClockBack⟩

private theorem TraceVisit.cleanWalk (h : TraceVisit r k t i n s) (run : ServiceTrace.Run r k t)
    (path : CleanProtectedWalk s u) (low : u.RIP.toNat < 0x100004c6e) :
    TraceCut r k t i ∨ ∃ m, n ≤ m ∧ TraceVisit r k t i m u ∧ CleanLow r n m := by
  rcases protectedCleanThrough ServiceTrace.advanceThrough certQuiet
      run.horizon run.view run.forms path h.lo h.hi h.atTick
      (fun {_} dest => TlsEntrySp.Observation.low dest low) with
    ⟨steps,last⟩ | ⟨m,le,hi,steps,here⟩
  · exact .inl ⟨h.extend (fun j lo hi => (steps j lo hi).1),last⟩
  exact .inr ⟨m,le,h.next le hi (fun j a b => (steps j a b).1) here,
    fun j a b => (steps j a b).2⟩

private theorem cleanClockRules (i : Nat) (run : ServiceTrace.Run r k t) :
    ClockRules (zone := SiteScope.noFill) r k t (TraceVisit r k t i) (TraceCut r k t i)
      (CleanLow r) := by
  refine ClockRules.mk (zone := SiteScope.noFill) (r := r) (k := k) (t := t)
    (visit := TraceVisit r k t i) (halt := TraceCut r k t i) (interval := CleanLow r)
    (fun a b => CleanLow.join a b) ?_ ?_
  · intro n a b link path target
    exact link.cleanWalk run path target.2
  · intro n src j d a x vs link frame call enter target safe _ final ordinary high
    obtain ⟨p,req,pre⟩ := HighMain.BootTime.callProtected (zone := SiteScope.noFill)
      (n := d) frame call enter high
    have request := CertClockCall.toClockCall (zone := SiteScope.noFill) req
    rcases link.cleanWalk run pre (by rw [request.request.pos.ip]; decide)
      with done | ⟨l,le,mid,first⟩
    · exact .inl done
    rcases ServiceTrace.clockAtSite run request high mid.lo mid.hi mid.atTick with
      ⟨steps,last⟩ | ⟨q,lq,hi,steps,lt,b,value,here,edge,resp,site⟩
    · exact .inl ⟨mid.extend steps,last⟩
    have issued : CleanLow r l q := by
      intro y ly yq user
      rw [site y ly yq user]
      decide
    have resumed := mid.next lq hi steps here
    obtain ⟨u,back,tail⟩ := HighMain.BootTime.backProtected (zone := SiteScope.noFill)
      (env := physicalEnv r k t) req frame edge resp target safe ordinary
    have result := CertClockBack.toClockBack (zone := SiteScope.noFill) back
    rcases resumed.cleanWalk run tail (by rw [result.frame.rip]; exact final.2)
      with done | ⟨m,later,last,finish⟩
    · exact .inl done
    exact .inr ⟨m,p,b,u,value,Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le lt later),last,
      (first.join issued).join finish,request,resp,result⟩

theorem turnThrough : TurnThrough := by
  intro r k t i s run lo hi here point write
  rcases turnWith (cleanClockRules i run) (.beginVisit lo hi here) point write
    with done | ⟨m,u,value,_,last,result,same,clean⟩
  · exact .inl done
  exact .inr ⟨m,last.first,last.hi,last.regular,u,value,last.atTick,result,same,clean⟩

theorem traceWallRule (i : Nat) (run : ServiceTrace.Run r k t) (wall : WallTimeThrough) :
    WallRule r k t (TraceVisit r k t i) (TraceCut r k t i) 0x103fef930 := by
  intro n b link point ret zero sp
  rcases wall run link.lo link.hi link.atTick point ret zero sp with
    ⟨steps,last⟩ | ⟨m,le,hi,steps,c,reading,here,result,same⟩
  · exact .inl ⟨link.extend steps,last⟩
  exact .inr ⟨m,c,reading,le,link.next le hi steps here,result,same⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry
