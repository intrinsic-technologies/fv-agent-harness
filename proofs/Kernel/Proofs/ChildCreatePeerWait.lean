import Kernel.Proofs.ChildCreatePeerAnswer
import Kernel.Proofs.ProcessSwitchWaitRow
import Kernel.Proofs.FamilyWait4Effects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall procWord stateCell state_field raxCell rax_field Kept0)
open SlotModel.Schedule (stateWord ParkedBytes HeldBytes)
open RunGuardCold
open ProcessSwitch (byUser Approach approachAnswer approachParked Frames waitStored)
open NetRun.DenialVisit (PhysicalEntry VisitInvariant LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j k l n : Nat} {i q : Fin 16} {ip : Addr}

theorem blockedPeer (p : Blocked.Ready w e sig b i j k c) (other : i ≠ 1)
    (lo : j < k) (hi : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (run : stateWord c.cpu.external 1 = 1) (old : Exclusive c q) :
    ∃ m d, j < m ∧ m ≤ l ∧ Approach w e sig b m d ∧
      stateWord d.cpu.external 1 = 1 ∧ Exclusive d q := by
  have runnable : memLoad c.cpu.external (stateCell i) 32 = 1 := by
    rw [state_field]
    exact p.runnable
  have nr : memLoad c.cpu.external (raxCell i) 64 ≠ 6 := by
    rw [rax_field]
    change procWord i c.cpu.external 14 ≠ 6
    rw [p.retry.ax]
    intro six
    have el := p.retry.eligible
    rw [six] at el
    revert el
    unfold Assembly.Slice.RetryNumber
    decide
  have plan := Fresh.VisitWrite.blockPlan (sig := sig) (l := k) p.boot.2.1 p.selected p.reply
    p.ret runnable p.block nr
  obtain ⟨m,d,km,ml,path,_,sel,kept,data,store⟩ := byUser plan
    (fun s => s.raw.kernel.priv.1) p.actual p.covered hi user
  have raw := path.map (Q := Blocked.Tick w e sig) fun _ _ _ _ _ s => s.raw
  have mx := raw.fold (fun _ z => z.cpu.MXCSR = c.cpu.MXCSR) rfl
    fun _ _ _ _ prev _ hit => hit.mxcsr.trans prev
  have park := Blocked.scanBlocked p.waitingScan raw sel kept data mx store p.runnable p.saved p.retry
  have fr := Frames.block p.selected.ready sel.ready raw store
  have state := (fr.peer 1 (Ne.symm other)).load (n := 32) ((ParkedBytes.state 1).mono
    fun _ hp => HeldBytes.ofParked hp)
  have files := raw.fold (fun _ y => Frame Registry.fileBytes c.cpu.external y.cpu.external)
    (.refl _) fun _ _ _ _ before _ tick => before.trans tick.files
  exact ⟨m,d,by omega,ml,approachParked park,state.trans run,
    (PreservedTables.files (x := c) (y := d) files).2 q old⟩

private theorem finishWait (reply : Fresh.VisitWait.AtReply w e sig b j i k c) (other : i ≠ 1)
    (lo : j < k) (hi : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (run : stateWord c.cpu.external 1 = 1) (old : Exclusive c q) :
    ∃ m d, j < m ∧ m ≤ l ∧ Approach w e sig b m d ∧
      stateWord d.cpu.external 1 = 1 ∧ Exclusive d q := by
  obtain ⟨stop,branch⟩ := reply
  rcases branch with ⟨ready,_⟩ | ⟨_,_,ans⟩
  · exact blockedPeer ready other lo hi user run old
  obtain ⟨v,_,env,rep,top,runnable,nb,rd,kc,out⟩ := ans
  have plan := Fresh.VisitWrite.replyPlan (sig := sig) (l := k)
    env rep top runnable nb rd kc
  obtain ⟨m,d,km,ml,_,_,post⟩ := byUser plan
    (fun s => s.1.1.kernel.priv.1) stop.actual stop.covered hi user
  obtain ⟨⟨_,ready⟩,_⟩ := out post
  have files := post.1.fold (fun _ y => Frame Registry.fileBytes c.cpu.external y.cpu.external)
    (.refl _) fun _ _ _ _ prev _ tick => prev.trans (tick.1.frame.mono Fresh.kept_files)
  have roles := post.1.fold (fun _ y => Frame ProcessRun.RoleBytes c.cpu.external y.cpu.external)
    (.refl _) fun _ _ _ _ prev _ tick => prev.trans (tick.1.frame.mono Fresh.kept_roles)
  have state := roles.load (n := 32) (ProcessRun.role_inside 1 (off := 688) (by decide) (by decide))
  exact ⟨m,d,by omega,ml,approachAnswer ready,state.trans run,
    (PreservedTables.files (x := c) (y := d) files).2 q old⟩

private theorem waitReply (start : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 24) (other : i ≠ 1)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (alive : Transport.live ProcessView.link (traceWith e sig b j) 1)
    (run : stateWord (traceWith e sig b j).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b j) q) :
    ∃ m d, j < m ∧ m ≤ l ∧ Approach w e sig b m d ∧
      stateWord d.cpu.external 1 = 1 ∧ Exclusive d q := by
  have entry : PhysicalEntry VisitInvariant w e sig b j i :=
    (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry
      start).backedVisit.forgetBacking
  obtain ⟨_,front⟩ := RunGuardCold.Fresh.VisitRead.entryPlan entry call (cost := 185) fun o =>
    RunGuardCold.Fresh.VisitWait.routedWait4 o nr
  obtain ⟨u,h,lu,ul,span,_,req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    byUser front (fun s => s.priv) rfl entry.here.covered lt user
  have hd24 : SlotModel.SysTransition.Handler y 24 0x200cae x := by
    rw [nr] at hd
    exact hd
  have atH := RunGuardCold.Fresh.VisitWait.handler entry call pre ent hist rd kc kp fresh hd24 mt
  have cut := entry.cut span
  obtain ⟨_,_,plan⟩ := atH.body entry cut ent kp hm req
  obtain ⟨t,c,ut,tl,sp,_,⟨C,path⟩,_,post⟩ :=
    byUser plan (fun s => s.priv) cut.actual cut.covered ul user
  have stop := entry.cut (span.trans sp)
  have copy := Fresh.VisitWait.atReply entry call nr pre ent hist rd kc kp dk fresh
    hd24 mt atH cut stop path (by omega) post
  have stored := (waitStored call ent fresh hd24 mt post.1.2).1
  have state := (stored.peer 1 (Ne.symm other) alive).load (n := 32)
    ((ParkedBytes.state 1).mono fun _ hp => .inr hp)
  have first : Frame FsRun.TableBytes (traceWith e sig b j).cpu.external a.cpu.external :=
    ent.frame.mono fun _ hp => hp.records.input
  have frontFrame : Frame FsRun.TableBytes a.cpu.external h.cpu.external :=
    (Fresh.toEntry fresh hd24 mt).mono fun _ hp => ⟨hp.records.input,hp.call i⟩
  obtain ⟨_,_,_,_,_,_,_,⟨z,done,sh⟩,_,stable⟩ := post.1.2
  have actual : Frame (Kept0 0x123ff18 h.cpu.external) h.cpu.external c.cpu.external :=
    SlotModel.SysTransition.waitActual ent.selected.ready.world (.inl rfl) done sh stable
  have body : Frame FsRun.TableBytes h.cpu.external c.cpu.external :=
    actual.mono fun _ hp => SlotModel.SysTransition.kept_tables (.inl rfl) hp
  exact finishWait copy other (by omega) tl user (state.trans run)
    (old.tables ((first.trans frontFrame).trans body))

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord)
open ProcessView (link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem Exclusive.waitVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d)
    (nr : (traceWith e sig b d).cpu.GPR[0].toNat = 24) (other : p ≠ 1)
    (user : (traceWith e sig b j).cpu.CPL = 3)
    (gap : ∀ u, d < u → u < j → (traceWith e sig b u).cpu.CPL ≠ 3)
    (live : ∀ u, d ≤ u → u ≤ j → Transport.live link (traceWith e sig b u) 1)
    (run : stateWord (traceWith e sig b d).cpu.external 1 = 1)
    (old : Exclusive (traceWith e sig b d) q) :
    stateWord (traceWith e sig b j).cpu.external 1 = 1 ∧ Exclusive (traceWith e sig b j) q := by
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono lt) call
  have pre := sim.state (cov.mono (Nat.le_of_lt lt))
  have stop := user
  rw [sim.state cov] at stop
  have alive := live d (Nat.le_refl _) (Nat.le_of_lt lt)
  rw [pre] at run old nr alive
  obtain ⟨_,_,lo,hi,step,state,held⟩ := waitReply ent issued (BitVec.eq_of_toNat_eq nr)
    other lt stop alive run old
  exact Exclusive.throughApproach keep step state lo hi cov user gap live held

end Kernel.Proofs.Direct.ChildCreate
