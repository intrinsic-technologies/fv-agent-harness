import Kernel.Proofs.ProcessSwitchTokenResult
import Kernel.Proofs.ProcessSwitchAnswerReturns
import Kernel.Proofs.ProcessSwitchScheduleFp
import Kernel.Proofs.ServiceNoFileTimeSimdPrefix

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open Kernel.Spec.Execution
open SlotModel.SysTransition (CodeCheck)
open SlotModel.SysTransition.Driver.Framed (Prefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option backward.isDefEq.lazyWhnfCore true
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k j l : Nat}

private theorem Token.step {a c : PlatformState} {o : StepObs}
    (hw : valid w)
    (hit : ProcessOutside.WithMetadata (SlotModel.RandomRow.CallTick 0 w e sig b) k a c o) :
    a.cpu.CPL = 0 ∧ Simd a c := by
  rcases hit.1 with pre | ⟨⟨rt,_⟩,_⟩
  · exact ⟨(Prefix.passive (b := b) hw pre).1.priv,prefixSimd pre⟩
  have secure := (CodeCheck.control (CodeCheck.dropRx (CodeCheck.dropSlot rt.1))).1
  exact ⟨secure.priv.1,secure.simd⟩

/-- Trace the saved reply through intervening scheduler choices until the
same service next reaches user mode. The scheduler preserves both the copied
token bytes and all other bytes of the service slot. -/
theorem ImageCuts.tokenReturn (cuts : ImageCuts) (boot : Booted pin w e b)
    (_first : FirstUser (traceWith e sig b) k) (_kj : k ≤ j)
    (cov : CoveredPrefix e sig b l) (next : ProcessView.Next (traceWith e sig b) 0 j l)
    (call : ProcessView.Call pin (traceWith e sig b) 0 j)
    (nr : ProcessView.nr (traceWith e sig b) j = 36)
    (mapped : ∀ i < 1024, ∃ p, userByteAddress (traceWith e sig b j).cpu.external 0
      ((traceWith e sig b j).cpu.GPR[7].toNat+i) true p)
    (physical : Token.Plan) :
    ProcessView.Registers (traceWith e sig b) j l ∧
    Simd (traceWith e sig b j) (traceWith e sig b l) ∧
    Token.Result w (traceWith e sig b j) (traceWith e sig b l) := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  have lt := next.order
  have atJ := sim.state (cov.mono (Nat.le_of_lt lt))
  obtain ⟨entry,n,ip,issued⟩ := ProcessBoundary.issued boot (cov.mono lt) call
  have origin := issued.start.origin
  have svc := (origin.roles.active_service origin.entered.2.1 origin.runnable origin.current).1
  have user := next.stop.1
  rw [sim.state cov] at user
  unfold ProcessView.nr at nr
  rw [atJ] at nr mapped
  have num : regRax (Checked.Execution.traceWith e sig b j).cpu = 36 :=
    BitVec.eq_of_toNat_eq nr
  obtain ⟨_,_,plan⟩ := physical (handlerEntry entry) issued num svc mapped
  obtain ⟨q,d,lo,hi,path,actual,r,_,pos,pick,res,keep,receipt⟩ :=
    byUser plan (fun s => (Token.step boot.1 s).1) rfl entry.here.covered lt user
  have jq : j < q := by omega
  have ready := pick.ready pos res
  have wait := Waiting.answerReady (t := q) issued.start pick.post.answer ready
    (by rw [actual]; exact .refl _)
  obtain ⟨c,done,reads,_⟩ := ImageCuts.answerReturns cuts wait ready jq hi cov next
  obtain ⟨regs,ax,_⟩ := done.registers sim lt
  have unchanged := done.unchanged sim hi reads
  rw [sim.state (cov.mono hi),actual] at unchanged
  refine ⟨regs,?_,?_⟩
  · have held : FpHeld 0 (Checked.Execution.traceWith e sig b j) d :=
      .inl ⟨ready.waitingScan.owner,
        (callSimd issued).trans (simdSpan path fun _ s => (Token.step boot.1 s).2)⟩
    rw [atJ]
    exact held.complete cuts boot (approachAnswer ready) jq hi cov next
  · rw [atJ]
    exact receipt.result entry.src.user.cpu.ready.slot.focus.tree keep unchanged ax

end Kernel.Proofs.Direct.ProcessSwitch
