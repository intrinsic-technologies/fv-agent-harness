import Harness.Proofs.AppWalkResume
import Harness.Proofs.AppWalkService
import Harness.Proofs.HighMainSpec
import Harness.Proofs.ServiceHighPostSpec
import Harness.Proofs.ProcessTransportCursorPreserve

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def TestPath : Prop :=
  ∀ {s : Slot.CPU}, At s 0x4aed →
    ∃ u, CertPath s u (if (dword s 0).toNat = 0 then 0x4bf6 else 0x4af5) ∧ gpr u = gpr s

theorem restingAfter {r : KernelRun} {k : Nat} {s u v : Slot.CPU} {y z : Socket}
    {raw : Bytes} (rest : Resting r k z s) (back : PostReturn s u y raw)
    (valid : raw ≠ []) (mem : v.external = u.external) :
    Resting r k y v := by
  obtain ⟨state,idle,scrub⟩ := back.again valid
  refine ⟨?_,idle,by rw [mem]; exact scrub,?_⟩
  · refine ⟨by rw [mem]; exact state.tx,?_,fun ne => (ne idle).elim,
      fun ne => (ne idle).elim,?_,?_⟩
    · unfold StateAt
      rw [mem]
      exact state.state
    · simp [idle]
    · simp [idle]
  intro keyed
  rw [mem]
  intro i hi
  have len : i < 6 := hi
  have addr : (bump Secure.accessAddr i).toNat = 0x100de79a4 + i := by
    rw [History.Machine.addr]
    all_goals simp only [show Secure.accessAddr.toNat = 0x100de79a4 by rfl] <;> omega
  exact (back.keep (bump Secure.accessAddr i) (by omega) (by omega)).trans (rest.address keyed i hi)

theorem restingAfterReach {r : KernelRun} {k : Nat} {s u v : Slot.CPU} {y z : Socket}
    {raw : Bytes} (rest : Resting r k z s) (back : PostReturn s u y raw)
    (valid : raw ≠ []) (_reach : Reach (config r k) y) (mem : v.external = u.external) :
    Resting r k y v :=
  restingAfter rest back valid mem

theorem route (cold : ColdStart) (boot : HighMain.Boot) (head : HighMain.Header)
    (post : HighPost.Run) (test : TestPath) (reply : HighMain.Reply)
    (reject : HighMain.Rejected) : Route := by
  intro r ed k t pin p first view tls forms dispatch sends n z s _ link control
  have run : HighMain.Run r k t :=
    ⟨⟨ed,pin⟩,p,first,view,tls,forms,dispatch,sends⟩
  cases control with
  | boot guest _ _ =>
    rcases cold p view forms guest link with done | ⟨m,root,lt,next,_,entry⟩
    · exact .inl done
    rcases boot run guest entry next with done | ⟨l,u,later,last,rest,supply,load,_,h,pre⟩
    · exact .inl done
    exact .inr ⟨l,{},u,Nat.lt_trans lt later,last,.header rest supply load h pre⟩
  | header rest supply load h pre =>
    rcases head run link rest supply load h pre with done | ⟨m,u,lt,last,again,_,_,call⟩
    · exact .inl done
    exact .inr ⟨m,_,u,lt,last,.post again supply load call⟩
  | post rest supply load call =>
    rcases post pin p first view tls forms dispatch sends link rest call with
      done | ⟨m,y,u,raw,lt,next,rawBack⟩
    · exact .inl done
    obtain ⟨_,here,_,_⟩ := resumeFrame call rawBack.toPostBack
    obtain ⟨v,path,regs⟩ := test here
    rcases next.walk p (p.simulates view forms) path.walk with done | ⟨l,le,last⟩
    · exact .inl done
    have result := resumeResult call rawBack.toPostBack path.forget regs
    split at result
    · exact .inl (reject run last result)
    · rename_i valid
      exact .inr ⟨l,y,v,Nat.lt_of_lt_of_le lt le,last,
        .reply (restingAfterReach rest rawBack valid next.reach path.mem) supply load result valid⟩
  | reply rest supply load result valid =>
    rcases reply run link rest supply load result valid with done | ⟨m,u,lt,last,again,h,pre⟩
    · exact .inl done
    exact .inr ⟨m,_,u,lt,last,.header again supply load h pre⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
