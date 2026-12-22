import Harness.Proofs.HighHttpRegularSpec
import Harness.Proofs.ProcessScrubClean
import Harness.Proofs.ProcessScrubQuiet
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessTlsEntrySpEdges
import Harness.Proofs.ProcessTransportActiveSetup
import Harness.Proofs.ProcessTransportAppReadRegularSpec
import Harness.Proofs.ProcessTransportCursorSession
import Harness.Proofs.ServiceHighPostTraceSpec
import Harness.Proofs.ServiceStringPostHistory

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PageTable
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.KernelSupport.LifterPaging (mapped_read)
open _root_.Harness.Proofs.ProcessScrub
  (serviceCleanThrough protectedCleanThrough serviceQuiet certQuiet Regular AtCall)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

namespace Physical

structure Visit (r : KernelRun) (k t i : Nat) (z : Socket) (s : Slot.CPU) : Prop where
  lo : k ≤ i
  hi : i ≤ t
  boundary : Boundary r i s
  reach : Reach (AppWalk.config r k) z
  online : z.phase = .online
  setup : ActiveSetup r k i
  history : PostHistory r k i
  network : ∃ peer, Recv.NetworkAt s (AppWalk.config r k) z peer

def journal (r : KernelRun) (k t : Nat) : HighLines.Journal where
  ready := fun _ _ => True
  keep := fun _ _ => trivial
  span i j _ := ServiceTrace.During (Regular r k t) i j
  visit := Visit r k t
  cut i := ServiceTrace.During (Regular r k t) i t ∧ ¬ AtCall r t
  dest pc := HighLines.SafePC pc ∧ pc.toNat < 0x100004c6e
  localPC := by
    intro j lo hi
    have addr : (pcAt j).toNat = 0x100000000 + j := by
      change (BitVec.ofNat 64 0x100000000 + BitVec.ofNat 64 j).toNat = _
      rw [← BitVec.ofNat_add,BitVec.toNat_ofNat]
      omega
    refine ⟨⟨?_,?_,?_⟩,by omega⟩
    all_goals
      intro eq
      rw [eq] at addr
      first
      | change 0x1000049b8 = _ at addr; omega
      | change 0x100001a82 = _ at addr; omega
      | change 0x1000018cc = _ at addr; omega
  refill := by decide
  join := fun left right _ => ServiceTrace.During.join left right
  extend := fun left done => ⟨ServiceTrace.During.join left done.1,done.2⟩

variable {r : KernelRun} {k i j t : Nat} {s u : Slot.CPU} {z : Socket}

private theorem access (p : ServiceTrace.Run r k t) (lo : k ≤ j) (hi : j ≤ t)
    (here : Boundary r j u) : GlobalAccess u := by
  apply GlobalAccess.backed
  have live := p.view.backed 0 j (by omega) (by omega) here.user
  intro x valid
  have h := here.agree.bytes x.toNat valid
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at h
  have addr : (Window.view Slot.home Slot.pages).vaToPa x = some (Slot.phys x) :=
    Window.translates.mpr ⟨valid,rfl⟩
  have same := (mapped_read u.external addr).symm.trans h
  have ok := live _ (userByteAddress_in_slot (here.mapped _ valid))
  exact (congrArg Option.isSome same).trans ok

private theorem low (step : CertStep s u) : s.RIP.toNat < 0x100004c6e := by
  obtain ⟨op,ip,_,_,_,lt,_⟩ := step.certified
  rw [ip]
  change (BitVec.ofNat 64 0x100000000 + BitVec.ofNat 64 op.off).toNat < 0x100004c6e
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat]
  omega

theorem ordinary (p : ServiceTrace.Run r k t) :
    HighLines.ProtectedOrdinary (journal r k t) := by
  refine ⟨fun _ h => h.1,?_⟩
  intro s u i z start path same dest
  change Visit r k t i z s at start
  change HighLines.SafePC u.RIP ∧ u.RIP.toNat < 0x100004c6e at dest
  cases path with
  | nil => exact .inr ⟨i,Nat.le_refl _,fun _ => rfl,start,ServiceTrace.During.empty⟩
  | cons edge write target tail =>
    have step := CleanProtectedWalk.step edge
    rcases serviceCleanThrough ServiceTrace.advanceThrough serviceQuiet
        p.horizon p.view p.forms step.service target write (low step)
        (CleanProtectedWalk.miss edge) start.lo start.hi start.boundary
        (fun b => TlsEntrySp.Observation.walk b (CleanProtectedWalk.forget tail).walk
          (fun a => TlsEntrySp.Observation.low a dest.2)) with
      ⟨observed,last⟩ | ⟨m,_,mt,first,lt,mid⟩
    · exact .inl ⟨fun l il lt => (observed l il lt).1,last⟩
    have km := Nat.le_trans start.lo (Nat.le_of_lt lt)
    rcases protectedCleanThrough ServiceTrace.advanceThrough certQuiet
        p.horizon p.view p.forms tail km mt mid
        (fun a => TlsEntrySp.Observation.low a dest.2) with
      ⟨more,last⟩ | ⟨j,mj,jt,more,here⟩
    · have full := ServiceTrace.During.join first more
      exact .inl ⟨fun l il lt => (full l il lt).1,last⟩
    obtain ⟨peer,network⟩ := start.network
    have kj := Nat.le_trans km mj
    have ij := Nat.le_trans (Nat.le_of_lt lt) mj
    have full := ServiceTrace.During.join first more
    have region : CleanLow r i j := fun l il lj => (full l il lj).2
    have visit : Visit r k t j z u :=
      ⟨kj,jt,here,start.reach,start.online,start.setup.advance ij (NoReset.low region),
        start.history.low ij region,peer,network.preserve start.reach same (access p kj jt here)⟩
    exact .inr ⟨j,ij,fun bad => False.elim (by omega),visit,fun l il lj => (full l il lj).1⟩

theorem read (callee : AppRead.RegularWalk) (p : ServiceTrace.Run r k t)
    (key : Main.bootKey r k ≠ none) : HighLines.ProtectedReadTrace (journal r k t) := by
  intro i z s start _ point depth ptr len space
  change Visit r k t i z s at start
  change Secure.globalEnd + 5216 ≤ (stackPtr s).toNat ∧ (stackPtr s).toNat ≤ 0x103ff0000 at depth
  obtain ⟨peer,net⟩ := start.network
  rcases callee p start.lo start.hi start.boundary start.reach start.online net key
      point ptr len space depth.1 depth.2 start.setup start.history with
    done | ⟨j,ij,jt,steps,lt,y,q,u,bs,here,reach,phase,network,prior,result,seg,history⟩
  · exact .inl done
  have next : Visit r k t j y u :=
    ⟨Nat.le_trans start.lo ij,jt,here,reach,phase,start.setup.advance ij seg,history,q,network⟩
  exact .inr ⟨j,y,u,bs,lt,next,fun _ => trivial,prior,steps,result⟩

end Physical

theorem traceResponse (callee : AppRead.RegularWalk) (reads : HighLines.ProtectedReads)
    (parse : ProtectedParser) : HighPost.TraceResponse := by
  intro r k t i z peer s run lo hi here reach key online net input stack setup history
  have ordinary := Physical.ordinary run
  obtain ⟨line,byte⟩ := reads ordinary (Physical.read callee run key)
  have first : Physical.Visit r k t i z s := ⟨lo,hi,here,reach,online,setup,history,peer,net⟩
  have back : (Physical.journal r k t).dest (pcAt 0x1bd6) := by
    change HighLines.SafePC (pcAt 0x1bd6) ∧ (pcAt 0x1bd6).toNat < 0x100004c6e
    decide
  rcases parse (A := Physical.journal r k t) (fun _ => ServiceTrace.During.empty)
      back ordinary line byte (n := i) (z := z) first trivial input stack with
    done | ⟨m,y,u,bs,lt,last,_,span,result,_⟩
  · exact .inl done
  change Physical.Visit r k t m y u at last
  obtain ⟨q,network⟩ := last.network
  exact .inr ⟨m,Nat.le_of_lt lt,last.hi,span,y,q,u,_,last.boundary,last.reach,
    last.online,network,result,last.setup,last.history⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
