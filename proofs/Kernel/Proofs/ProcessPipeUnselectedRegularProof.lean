import Kernel.Proofs.ProcessPipeUnselectedRegular
import Kernel.Proofs.ProcessPipeUnselectedRegularDispatch
import Kernel.Proofs.ProcessPipeUnselectedRegularPlan
import Kernel.Proofs.ProcessPipeUnselectedFresh

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open SlotModel.SysTransition
open RunGuardCold.Fresh (Tick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

def RegularCountFrame : Prop :=
  ∀ {w e sig i s t obs p}, valid w →
    ReadCheck (i ≠ 0) PhysKeep (handlerStores w i true) w e sig t
      ((s : TraceStates) t) (s (t+1)) obs →
    Rings.count s (t+1) p = Rings.count s t p

theorem regularFreshWrite (pair : FreshPairing) (counts : RegularCountFrame) :
    RegularFreshWrite 1 := by
  intro w e sig b k j i n ip l entry call
  dsimp only
  rintro _ cov jl num ⟨f,o,fd,slot,kind⟩
  have boot := entry.here.boot
  have sim := ProcessBoundary.replay (sig := sig) boot
  have atJ := sim.state (cov.mono (Nat.le_of_lt jl))
  have number : (regRax (Checked.Execution.traceWith e sig b j).cpu).toNat = scalar true := by
    unfold nr at num
    rw [atJ] at num
    exact num
  rcases freshDispatch sim cov call jl number with ⟨u,ju,ul,pre,route⟩ | pending
  case inr =>
    exact .inr ⟨pending.1,fun _ lo hi _ _ _ event => pending.2.noCommit lo hi event⟩
  have input := route.input entry call number
  obtain ⟨arg,row,tag⟩ := route.regularWrite (f := f) (o := o) atJ ju pre fd slot kind
  obtain ⟨m,pos,plan⟩ := regularWritePlan (sig := sig) (u := u) (C := i ≠ 0)
    (a := traceWith e sig b u) (i := i) (f := f) (o := o) (sp := freshStack true)
    (ret := 0x200cae) boot.2.1 boot.1 id input.source arg row (.inl tag)
    input.ready input.seg input.code
  let P := ReadCheck (i ≠ 0) PhysKeep (handlerStores w i true) w e sig
  have check : ∀ v a c obs, P v a c obs →
      CodeCheck (fun _ => False) (handlerStores w i true) w e sig
        (TameKcR (i ≠ 0) (NonRow PhysKeep) e sig) v a c obs := by
    intro v a c obs step
    have code := CodeCheck.dropRx step
    exact ⟨⟨code.control,⟨fun d b mem hp => code.check.1.1 d b mem hp.1,code.check.1.2⟩,
      code.check.2⟩,code.skip⟩
  have paired := freshPair (wr := true) pair route entry plan check
  have quiet {r c} (hi : r ≤ l)
      (path : Span e sig (fun t x y obs => P t x y obs ∧ Tick w e sig b t x y obs)
        u (traceWith e sig b u) r c) :
      ∀ v, u ≤ v → v < r → ∀ q wr xs, ¬ Commit (traceWith e sig b) k v q wr xs := by
    intro v lo vr q wr xs event
    have step := freshStep sim (cov.mono hi) rfl path lo vr
    exact commitChanged event (counts (s := traceWith e sig b) (t := v) (p := q)
      (i := i) boot.1 step.1)
  rcases freshUntil sim cov ul rfl paired (fun step => (check _ _ _ _ step.1).control.1.priv.1)
      with ⟨r,lo,rl,path,out⟩ | pending
  case inr =>
    have empty : FreshQuiet (traceWith e sig b) l l := fun _ h g => by omega
    exact .inr ⟨pending.1,quietAcross pre (quiet (Nat.le_refl _) pending.2) empty⟩
  obtain ⟨rp,blocked⟩ := freshFinish route entry call number check path out.1
  have frame := freshAttemptFrame (r := r) route entry call number out.1
  have silent := quiet rl path
  rcases freshTailPeers sim entry call cov (freshEligible number) rp (by omega) rl blocked with
    ⟨d,x,rd,dl,post,peers,result⟩ | ⟨stop,post⟩
  · rcases result with ⟨block,_⟩ | ⟨_,answer,waiting⟩
    · exact (out.2.1 block).elim
    exact .inl ⟨d,x,by omega,dl,quietAcross pre silent post,FreshReplyPeers.full peers frame,
      _,r,answer,waiting⟩
  exact .inr ⟨stop,quietAcross pre silent post⟩

end Kernel.Proofs.Direct.ProcessPipeCall
