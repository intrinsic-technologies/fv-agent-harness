import Kernel.Proofs.ChildCreatePeerStat
import Kernel.Proofs.ChildCreatePeerPathBody
import Kernel.Proofs.ChildCreatePeerDents

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildCreate
open ProcessSwitch (handlerEntry byUser approachAnswer Approach)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open SlotModel.FsRun.FamilyFiles (AllowedEntry allowedEntry)
open RunGuardCold.Fresh (HistKept EndAt Replied finishAt)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Assembly.Slice (LaterUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j l n t : Nat} {i : Fin 16} {ip : Addr}

theorem nonblockingExclusive (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (rp : Replied w e sig b j i ip t c)
    (nb : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (atC : traceWith e sig b t = c) (cov : CoveredPrefix e sig b t)
    (jt : j+1+1 ≤ t) (tl : t ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (held : ∀ q, Exclusive (traceWith e sig b j) q → Exclusive c q) :
    ∃ m d, j < m ∧ m ≤ l ∧ Approach w e sig b m d ∧
      Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external ∧
      ∀ q, Exclusive (traceWith e sig b j) q → Exclusive d q := by
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have ans := SlotModel.RandomRow.Replied.answerFramed call.env entry.here entry.src chk
    call rp jt nb
  obtain ⟨m,d,lo,upper,reply,_,pick,res,_⟩ := byUser ans
    (fun s => (s.guarded entry.here.boot.1).priv) atC cov tl user
  have files := (SlotModel.SysTransition.Driver.Framed.Step.path reply).fold
    (fun _ y => Frame Registry.fileBytes c.cpu.external y.cpu.external) (.refl _)
    fun _ _ _ _ before _ tick => before.trans tick.files
  refine ⟨m,d,by omega,upper,approachAnswer (pick.ready (by decide) res),pick.post.answer.roles,?_⟩
  exact fun q old => (PreservedTables.files (x := c) (y := d) files).2 q (held q old)

private abbrev PeerCut (rr : Addr) : Prop :=
  ∀ {w e sig b j i n ip l}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → regRax (traceWith e sig b j).cpu = rr →
    j < l → (traceWith e sig b l).cpu.CPL = 3 → ∃ m d, j < m ∧ m ≤ l ∧ Approach w e sig b m d ∧
      Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external ∧
      ∀ q, Exclusive (traceWith e sig b j) q → Exclusive d q

private abbrev PeerBody (P : Addr → Prop) (rr : Addr)
    (B : InitialWorld → PlatformEnv → SignalSchedule → PlatformState → Check) : Prop :=
  ∀ {w e sig b j n i ip k a l h y x},
      LaterUser w e sig b j (traceWith e sig b j) i → IssuedCall w e sig b j i n ip →
      Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a →
      AtDispatchEntry w e sig b j i ip k a →
      Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h →
      SlotModel.SysTransition.Fresh i (view a) y →
      SlotModel.SysTransition.Handler y rr.toNat 0x200cae x → Matches x (view h) →
      AllowedEntry i (view h) → SlotModel.Ready w e h → SlotModel.KernelState h →
      restricted w h.cpu.external →
      ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (B w e sig b) cost l h (fun t c =>
        EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
          Frame P h.cpu.external c.cpu.external)

private theorem capTables {P : Addr → Prop} {rr land r : Addr} {depth dcost : Nat}
    (B : InitialWorld → PlatformEnv → SignalSchedule → PlatformState → Check)
    (inRange : rr.toNat < 36) (ordinary : rr ≠ 19)
    (route : SlotModel.SysTransition.Driver.Framed.Safe.Route 0x2082af land rr depth)
    (jump : SlotModel.SysTransition.Driver.Framed.Safe.TailCall land
      (SlotModel.SysTransition.handler rr.toNat))
    (deny : ∀ {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View},
      SlotModel.SysTransition.Origin s j i ip x → regRax (s j).cpu = rr →
      ProcessRun.field (s j) i ProcessRun.lm.procFsCapOff = 0 →
      SlotModel.SysTransition.Driver.Framed.Safe.Proof dcost x (SlotModel.SysTransition.Answer i x r))
    (dpos : 0 < dcost)
    (kernel : ∀ {w e sig b k a c o}, B w e sig b k a c o → a.cpu.CPL = 0)
    (body : PeerBody P rr B)
    (keep : ∀ {h c : PlatformState}, Frame P h.cpu.external c.cpu.external →
      ∀ q, Exclusive h q → Exclusive c q) : PeerCut rr := by
  intro w e sig b j i n ip l entry call nr lt user
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · obtain ⟨_,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
      fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env (deny ent.origin nr cap)
    exact framedTables entry call (by omega) plan lt user
  have ev := handlerEntry entry
  obtain ⟨_,front⟩ := RunGuardCold.Fresh.VisitRead.entryPlan ev call
    (cost := 162+((9+depth)+2)) fun o =>
      SlotModel.FsRun.VisitMkdir.Framed.routedFile o nr inRange ordinary route jump
  obtain ⟨u,h,lu,ul,span,atH,_,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    byUser front (fun s => s.priv) rfl entry.here.covered lt user
  rw [nr] at hd
  obtain ⟨_,pos,plan⟩ := body entry.src call pre ent hist fresh hd mt
    (allowedEntry entry.src ent fresh hd mt cap) rd kc hm
  have cov := (ev.cut span).covered
  obtain ⟨t,c,ut,tl,path,atC,out,nb,files⟩ := byUser plan kernel atH cov ul user
  have rp := finishAt entry.src call pre ent hist rd kp dk fresh hd mt out
  have start : Frame FsRun.TableBytes (traceWith e sig b j).cpu.external a.cpu.external :=
    ent.frame.mono fun _ hp => hp.records.input
  have frontFrame : Frame FsRun.TableBytes a.cpu.external h.cpu.external :=
    (RunGuardCold.Fresh.toEntry fresh hd mt).mono fun _ hp => ⟨hp.records.input,hp.call i⟩
  exact nonblockingExclusive entry call rp nb atC (path.traced atH cov).1 (by omega) tl user
    fun q old => keep (h := h) (c := c) files q (old.tables (start.trans frontFrame))

omit [Kernel.Proofs.NetworkConfig] in
private theorem fileKeep {h c : PlatformState}
    (frame : Frame Registry.fileBytes h.cpu.external c.cpu.external) :
    ∀ q, Exclusive h q → Exclusive c q :=
  (PreservedTables.files (x := h) (y := c) frame).2

open SlotModel.FsRun.Paths (BodyTick)
open SlotModel.SysTransition.Driver.Framed.Safe

private theorem pathCut {rr land : Addr} {depth : Nat}
    (pn : SlotModel.FsRun.Paths.PathNumber rr) (ordinary : rr ≠ 19)
    (route : Route 0x2082af land rr depth)
    (jump : TailCall land (SlotModel.SysTransition.handler rr.toNat))
    (body : PeerBody Registry.fileBytes rr BodyTick) : PeerCut rr := by
  have range : rr.toNat < 36 := by
    rcases pn with h | h | h | h <;> subst h <;> decide
  intro w e sig b j i n ip l entry call nr lt user
  refine capTables (r := SlotModel.FsRun.Paths.eacces) BodyTick range ordinary route jump ?_
    (SlotModel.FsRun.Paths.deniedCost_pos rr) (fun hit => (BodyTick.check hit).2.priv) body fileKeep
    entry call nr lt user
  intro s j i ip x o nr cap
  have d := SlotModel.FsRun.VisitMkdir.Framed.deniedAnswer o (nr.symm ▸ pn) cap
  rw [nr] at d
  exact d

private theorem mkdirCut : PeerCut 12 :=
  pathCut (.inl rfl) (by decide) routeMkdir tail208482
    (fun src call pre ent hist fresh hd mt ae rd kc hm =>
      SlotModel.FsRun.Paths.VisitMkdir.childMkdir src call pre ent hist fresh hd mt ae rd kc hm)

private theorem rmdirCut : PeerCut 13 :=
  pathCut (.inr (.inl rfl)) (by decide) routeRmdir tail208388
    (fun src call pre ent hist fresh hd mt ae rd kc hm =>
      SlotModel.FsRun.Paths.Remove.childRemove .rmdir src call pre ent hist fresh hd mt ae rd kc hm)

private theorem unlinkCut : PeerCut 14 :=
  pathCut (.inr (.inr (.inl rfl))) (by decide) routeUnlink tail20846a
    (fun src call pre ent hist fresh hd mt ae rd kc hm =>
      SlotModel.FsRun.Paths.Remove.childRemove .unlink src call pre ent hist fresh hd mt ae rd kc hm)

private theorem renameCut : PeerCut 15 :=
  pathCut (.inr (.inr (.inr rfl))) (by decide) routeRename tail20842c
    (fun src call pre ent hist fresh hd mt ae rd kc hm =>
      SlotModel.FsRun.Rename.childRename src call pre ent hist fresh hd mt ae rd kc hm)

open SlotModel.FsRun.VisitChmod (RowStep chmodDenied childChmod)
open SlotModel.FsRun.FamilyFiles (DentsVisit dentsDenied childDents)

private theorem chmodCut : PeerCut 10 :=
  capTables (P := Registry.fileBytes) (rr := 10) (r := 0xfffffffffffffff3) RowStep
    (by decide) (by decide) SlotModel.FsRun.VisitChmod.Framed.Safe.routeChmod
    SlotModel.FsRun.VisitChmod.Framed.Safe.tail20831a
    (fun o nr cap => chmodDenied o nr cap) (by decide)
    (fun hit => (RowStep.check hit).2.priv)
    (fun src call pre ent hist fresh hd mt ae rd kc hm =>
      childChmod src call pre ent hist fresh hd mt ae rd kc hm) fileKeep

private theorem getdentsCut : PeerCut 11 :=
  capTables (P := FsRun.TableBytes) (rr := 11) (r := 0xfffffffffffffff3)
    (dcost := 162 + ((9 + 10) + (2 + (4 + 14)))) DentsVisit
    (by decide) (by decide) SlotModel.FsRun.FamilyFiles.Framed.Safe.routeGetdents64
    SlotModel.FsRun.FamilyFiles.Framed.Safe.tail2083d2
    (fun o nr cap => dentsDenied o nr cap) (by decide)
    (fun hit => hit.2.1.2.2.2.2.1.priv)
    (fun src call pre ent hist fresh hd mt ae rd kc hm =>
      childDents src call pre ent hist fresh hd mt ae rd kc hm)
    (fun tables _ old => old.tables tables)

private theorem pathReply (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : 10 ≤ (regRax (traceWith e sig b j).cpu).toNat ∧
      (regRax (traceWith e sig b j).cpu).toNat ≤ 15)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m d, j < m ∧ m ≤ l ∧ Approach w e sig b m d ∧
      Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external ∧
      ∀ q, Exclusive (traceWith e sig b j) q → Exclusive d q := by
  let v := (regRax (traceWith e sig b j).cpu).toNat
  have which : v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 := by unfold v; omega
  rcases which with h | h | h | h | h | h
  · exact chmodCut entry call (BitVec.eq_of_toNat_eq h) lt user
  · exact getdentsCut entry call (BitVec.eq_of_toNat_eq h) lt user
  · exact mkdirCut entry call (BitVec.eq_of_toNat_eq h) lt user
  · exact rmdirCut entry call (BitVec.eq_of_toNat_eq h) lt user
  · exact unlinkCut entry call (BitVec.eq_of_toNat_eq h) lt user
  · exact renameCut entry call (BitVec.eq_of_toNat_eq h) lt user

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord)
open ProcessView (link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem Exclusive.pathVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d)
    (nr : 10 ≤ (traceWith e sig b d).cpu.GPR[0].toNat ∧
      (traceWith e sig b d).cpu.GPR[0].toNat ≤ 15)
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
  rw [pre] at run old nr
  obtain ⟨_,x,lo,hi,step,roles,kept⟩ := pathReply ent issued nr lt stop
  have state : stateWord x.cpu.external 1 = 1 :=
    (roles.load (n := 32) (ProcessRun.role_inside 1 (off := 688) (by decide) (by decide))).trans run
  exact Exclusive.throughApproach keep step state lo hi cov user gap live (kept q old)

end Kernel.Proofs.Direct.ChildCreate
