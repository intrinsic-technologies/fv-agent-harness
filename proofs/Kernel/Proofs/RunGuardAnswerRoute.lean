import Kernel.Proofs.RunGuardAnswerLanding

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (CheckedTick Costed UserResources LaterUser)
open Schedule (Logged ChangeDetail)
open SlotModel.Schedule (PeerChanged FreshStep FreshVisit stateWord)
open SlotModel.SysTransition (CanResume AnswerWords)
open BootPair (VisitAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i v : Fin 16} {ret r addr entry sp : Addr}
  {k l : Nat} {poll : Resume.Post}

theorem AnswerReady.freshUser (p : AnswerReady w e sig b (UserResources w) i r k x)
    (ne : i ≠ v) (path : Span e sig (Logged e sig (ChangeDetail w e sig i)) k x l y)
    (ch : PeerChanged w e sig i v 0x2070b2 addr l x y)
    (run : stateWord x.cpu.external v = 1)
    (ctx : RoleLoader.Context x.cpu.external v entry sp)
    (lo : entry.toNat < 2^47) (hi : sp.toNat < 2^47) :
    Resume.PlanCost e sig (CheckedTick w e sig b) 157 l y (fun t z =>
      Span e sig (Logged e sig (FreshStep w e sig)) l y t z ∧ l+157 ≤ t ∧
      FreshVisit w e sig v entry sp l y t z ∧ (∃ origin, AnswerWords i origin r z.cpu.external) ∧
      Here w e sig b t z ∧ LaterUser w e sig b t z v) := by
  have plan := restoreFresh p.boot.2.1 ch ne ctx lo hi
  apply (plan.history.map (Q := CheckedTick w e sig b) (fun _ _ _ _ _ step =>
    ⟨step.1.1.tick b (fun _ _ => step.1.2.control.text step.1.1.checked.priv),
      KeyHandoff.GuardCheck.fresh step.1.1⟩)).weaken
  rintro t z ⟨tail,len,out⟩
  obtain ⟨peers,pending⟩ := p.freshPeers ch ne ctx out
  obtain ⟨here,user,reg⟩ := p.freshArrival p.boot path ch run tail out
  exact ⟨tail,len,out,pending,here,user,reg,peers,
    (p.resources.change p.boot path ch).fresh p.boot tail out⟩

theorem AnswerReady.route (p : AnswerReady w e sig b (UserResources w) i r k x)
    (next : AnswerBranches w e sig b (UserResources w) poll)
    (saved : ∀ {v l y}, AnswerRestore w e sig b v 0x2070b2 l y →
      UserResources w y → Costed w e sig b (VisitAt w e sig b poll) l y) :
    Costed w e sig b (VisitAt w e sig b poll) k x := by
  rcases p.choice with ⟨skip,_⟩ | ⟨_,_,wait⟩ | ⟨v,d,ne,_,scan⟩
  · apply costedAfter (p.sameSlot skip) (by decide)
    rintro l y ⟨path,len,h⟩
    exact saved (p.sameRestore path (by omega) h) (p.resources.scan p.boot path h.toScanFrame)
  · exact next.blocked p wait
  apply costedAfter (p.changeChecked ne scan) (by omega)
  rintro l y ⟨path,len,ch⟩
  cases (p.peer ne scan.run).2 with
  | saved run reply =>
    exact saved (p.peerRestore ne run reply path (by omega) ch) (p.resources.change p.boot path ch)
  | fresh run ctx lo hi =>
    refine ⟨157,by decide,(p.freshUser ne path ch run ctx lo hi).weaken ?_⟩
    rintro _ _ ⟨_,_,_,_,here,user⟩
    exact .inl ⟨here,v,user⟩
  | blocked wait _ _ => exact absurd (scan.run.symm.trans wait) (by decide)

end Kernel.Proofs.Direct.RunGuardCold
