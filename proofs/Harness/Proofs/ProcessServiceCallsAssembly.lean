import Harness.Proofs.ProcessServiceCallsAssemblySpec
import Harness.Proofs.ProcessServiceCallsPrior
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessServiceCallsHistory
import Harness.Proofs.ProcessCut

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open Kernel.Spec.Guarantees
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (Step Cut)
open X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {k t i : Nat}

private def Ready (r : KernelRun) (k t i : Nat) : Prop :=
  ∃ (root s : Slot.CPU) (z : Socket) (loop : Main.Loop),
    Live r k t i s ∧ AppWalk.Resting r k z s ∧ Reach (AppWalk.config r k) z ∧
    Code.Supplies root ∧ Decode.Loaded root.external ∧ stackPtr root = 0x103feffb8 ∧
    Code.Header root s (Main.bootKey r k) loop ∧ Code.Prefix .requestHead s []

private theorem turn (read : Read) (request : Request) (post : Post)
    (resume : Resume) (reply : Reply) (run : Run r k t) (start : Ready r k t i) :
    Stage r k t i fun l => i < l ∧ Ready r k t l := by
  obtain ⟨root,s,z,loop,live,rest,reach,supply,load,sp,head,empty⟩ := start
  refine Through.bind (read run live rest head empty) ?_
  rintro a _ _ _ ⟨ia,u,xs,body,quiet,input,atBody,bytes,one⟩
  refine Through.bind (request (xs := xs) run body quiet supply load input atBody bytes one) ?_
  rintro j aj _ _ ⟨caller,v,entered,idle,posting⟩
  refine Through.bind (post run entered idle supply load posting sp reach) ?_
  rintro b jb _ _ ⟨w,y,raw,after,back,reached⟩
  refine Through.bind (resume run after idle posting back) ?_
  rintro c bc _ _ ⟨x,next,still,response,nonempty⟩
  refine Through.bind (reply run next still supply load response nonempty) ?_
  rintro l cl lt _ ⟨q,book,last,settled,header,emptyHead⟩
  exact .inr ⟨l,Nat.le_refl _,lt,.empty,by omega,root,q,y,book,last,settled,reached,
    supply,load,sp,header,emptyHead⟩

private theorem repeatTurns
    (step : ∀ j, Ready r k t j → Stage r k t j fun l => j < l ∧ Ready r k t l)
    (start : Ready r k t i) : During (Step r k t) i t ∧ Cut r k t := by
  suffices loop : ∀ fuel j : Nat, t ≤ j+fuel → Ready r k t j →
      During (Step r k t) j t ∧ Cut r k t from loop t i (by omega) start
  intro fuel
  induction fuel with
  | zero =>
    intro j le ready
    rcases step j ready with done | ⟨l,_,lt,_,jl,_⟩
    · exact done
    · omega
  | succ fuel ih =>
    intro j le ready
    rcases step j ready with done | ⟨l,_,_,steps,jl,next⟩
    · exact done
    obtain ⟨tail,cut⟩ := ih l (by omega) next
    exact ⟨steps.join tail,cut⟩

theorem assembly : Assembly := by
  intro boot read request post resume reply r k t s run guest here
  rcases boot run guest here with done | ⟨i,_,_,steps,root,u,began,live,rest,
      supply,load,head,empty,sp⟩
  · exact done
  have ready : Ready r k t i :=
    ⟨root,u,{},Main.start began,live,rest,.initial,supply,load,sp,head,empty⟩
  obtain ⟨tail,cut⟩ := repeatTurns (fun _ => turn read request post resume reply run) ready
  exact ⟨steps.join tail,cut⟩

theorem ViewAtCut.firstIndex (first : FirstUser r.state k) (le : k ≤ t) :
    k = userStart r t := by
  rcases (_root_.Harness.Proofs.ProcessCut.start r t).2 with found | ⟨_,none⟩
  · rcases Nat.lt_trichotomy k (userStart r t) with early | same | late
    · exact (found.2 k early first.1).elim
    · exact same
    · exact (first.2 _ late found.1).elim
  · exact (none k le first.1).elim

theorem callsAtCut (obs : _root_.Harness.Proofs.ProcessScrub.Observed) : ServiceCallsAtCut := by
  intro r ed k t pin p first _ tls _ _ _ i lo hi call
  exact ((obs r ed pin k t first (by omega) p.cov tls).1 i lo hi).allowed call

theorem serviceCalls (obs : _root_.Harness.Proofs.ProcessScrub.Observed) : ServiceCalls :=
  serviceCallsOfCut (callsAtCut obs)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
