import Kernel.Proofs.ProcessForkShort
import Kernel.Proofs.ProcessForkExhausted

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (RoleBytes)
open SlotModel.SysTransition (IssuedCall ForkNM OutsideFork)
open SlotModel.ProcessRun.Family (ForkRunL FStep exhaustedFrame exhaustedPost exhaustedWords)
open NetRun.DenialVisit
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {p : Fin 16} {j n t l : Nat} {ip : Addr}

theorem forkNoSlotReceipt (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (call : IssuedCall w e sig b j p n ip) (nr : regRax (traceWith e sig b j).cpu = 22)
    (app : Applied (traceWith e sig b) j t) (le : t ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (path : Span e sig (ForkRunL w e sig b p) (j+1) (traceWith e sig b (j+1)) t (traceWith e sig b t))
    (out : ForkExhaustedAt w e sig b j p ip t (traceWith e sig b t)) :
    ForkReceipt w e sig b p ip j l := by
  have visit : ForkVisitAt w e sig b j p ip t (traceWith e sig b t) :=
    .inl ⟨path,.inr (.inr out)⟩
  obtain ⟨h,x,⟨⟨k,a,pre,src,head⟩,fa⟩,scan,sel,kd,dd,mx,z,ret,mt⟩ := out
  have ax : (traceWith e sig b t).cpu.GPR[0] = 0xfffffffffffffff5 :=
    (congrArg (·[0]) mt.regs).trans ret.ax
  have cov := (path.traced rfl call.covered).1
  obtain ⟨m,y,tail,bound,len,ex⟩ :=
    KeyHandoff.before_user (exhaustedReply fa.entry ret sel mt kd dd mx call.env).toPrefix
      rfl cov (fun s => s.1.1.1.request.kernel.priv.1) le user
  have all := path.trans (tail.map (Q := ForkRunL w e sig b p) fun _ _ _ _ _ hit =>
    .inl (.inl (.inr hit)))
  have entry := forkService ent
  have base := entry.backedVisit.forgetBacking
  obtain ⟨physical,rolesAt⟩ := forkPrefixPhysical base all
  have order := app.order
  have scanEnd := scan.trans ((SlotModel.SysTransition.Driver.Framed.Step.path tail).map
    (Q := FStep w e sig) fun _ _ _ _ _ hit => .inl hit)
  obtain ⟨post,res⟩ := exhaustedPost (cost := 14) ent.src call pre src head fa scanEnd ex (by omega)
  have ready := RunGuardCold.Altered.Pick.ready
    ⟨ent.here,ent.src,(ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1,call,post⟩
    (by decide) res
  have priv := ready.selected.ready.core.priv
  have fr := exhaustedFrame fa ex
  have roles : Frame RoleBytes (traceWith e sig b j).cpu.external y.cpu.external :=
    (OutsideFork.guards fr).mono fun _ hp => .inr hp
  have away : regRax (traceWith e sig b j).cpu ≠ 34 ∧ regRax (traceWith e sig b j).cpu ≠ 35 ∧ regRax (traceWith e sig b j).cpu ≠ 36 := by
    rw [nr]
    decide
  have reply := shrinkingReply (s := traceWith e sig b) (t := t) (m := m)
    fun d low high => rolesAt d (by omega) high
  have cut : ForkCut w e sig b j p (traceWith e sig b t).cpu.GPR[0] m y := by
    rw [ax]
    exact ⟨base.cut physical,ready,
      transferHeld ent.src away (base.cut physical).actual priv roles fun _ ne => OutsideFork.held fr ne,
      entry.answerLocal physical priv ready.runnable roles (fun _ ne => OutsideFork.held fr ne)
        (fun _ ne => fr.mono fun _ hp => of_fds ne hp) (fr.mono fun _ hp => of_driver hp)
        (fr.mono fun _ hp => of_filter hp),
      queueOf (forkQueueStart ent) entry
        (all.map fun _ _ _ _ edge s => (ForkRunL.checked call.env ent.here.boot.1 edge s).2)
        (fr.mono fun _ hp => of_driver hp) (fr.mono fun _ hp => of_indices hp),
      reply m (by omega) (Nat.le_refl _)⟩
  apply cut.receipt visit base app (by omega) bound reply (forkReplyReads call.env ent.here.boot.1 tail p)
  · rw [ax]
    exact exhaustedWords fa ex
  · apply preparedPeers ent pre ((head.trans scanEnd).map (Q := Schedule.SaveCheck w e sig p)
      fun _ _ _ _ _ hit => .inl hit.altered.kernel)
    apply fr.mono
    intro q hp
    refine ⟨hp.1,hp.2.1,?_⟩
    exact fun win => hp.2.2 (.inl (by unfold Window at *; omega))
  · intro pos
    rw [ax] at pos
    exact absurd pos (by decide)

end Kernel.Proofs.Direct.ProcessFiles
