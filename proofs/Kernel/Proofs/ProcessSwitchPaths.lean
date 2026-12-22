import Kernel.Proofs.ProcessSwitchSimple
import Kernel.Proofs.FamilyFilesDentsQueue
import Kernel.Proofs.FamilyPathsRemoveQueue
import Kernel.Proofs.FamilyVmRenameQueue
import Kernel.Proofs.VisitChmodQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (field lm)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open SlotModel.FsRun.FamilyFiles (AllowedEntry allowedEntry)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (FilterBytes)
open RunGuardCold.Fresh (HistKept EndAt FreshKeep finishAt)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Assembly.Slice (LaterUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option pp.structureInstances false

def RegularCut (rr : Addr) : Prop :=
  ∀ {w e sig b j i n ip l}, PhysicalEntry LiveQueueVisits w e sig b j i →
    IssuedCall w e sig b j i n ip → regRax (traceWith e sig b j).cpu = rr →
    j < l → (traceWith e sig b l).cpu.CPL = 3 → CallCut w e sig b j i ip l

def PathBody (rr : Addr)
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
          Frame FilterBytes h.cpu.external c.cpu.external)

theorem capCut {rr land r : Addr} {depth dcost : Nat}
    (B : InitialWorld → PlatformEnv → SignalSchedule → PlatformState → Check)
    (inRange : rr.toNat < 36) (ordinary : rr ≠ 19)
    (route : SlotModel.SysTransition.Driver.Framed.Safe.Route 0x2082af land rr depth)
    (jump : SlotModel.SysTransition.Driver.Framed.Safe.TailCall land
      (SlotModel.SysTransition.handler rr.toNat))
    (deny : ∀ {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View},
      SlotModel.SysTransition.Origin s j i ip x → regRax (s j).cpu = rr →
      field (s j) i lm.procFsCapOff = 0 →
      SlotModel.SysTransition.Driver.Framed.Safe.Proof dcost x (SlotModel.SysTransition.Answer i x r))
    (dpos : 0 < dcost)
    (kernel : ∀ {w e sig b k a c o}, B w e sig b k a c o → a.cpu.CPL = 0)
    (body : PathBody rr B) : RegularCut rr := by
  intro w e sig b j i n ip l entry call nr lt user
  by_cases cap : field (traceWith e sig b j) i lm.procFsCapOff = 0
  · obtain ⟨_,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
      fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env (deny ent.origin nr cap)
    exact framedCut entry call (by omega) plan lt user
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
  obtain ⟨t,c,ut,tl,path,atC,out,nb,_⟩ := byUser plan kernel atH cov ul user
  have rp := finishAt entry.src call pre ent hist rd kp dk fresh hd mt out
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have ans := SlotModel.RandomRow.Replied.answerFramed call.env entry.here entry.src chk
    call rp (cost := 1) (by omega) nb
  obtain ⟨m,d,lo,upper,_,_,pick,res,fr⟩ := byUser ans
    (fun s => (s.guarded entry.here.boot.1).priv) atC (path.traced atH cov).1 tl user
  exact scheduledCut call (pick.ready (by decide) res) pick.post.answer
    (fun _ ne => FreshKeep.held fr ne) (by omega) upper

open SlotModel.FsRun.Paths (BodyTick)
open SlotModel.SysTransition.Driver.Framed.Safe

theorem pathCut {rr land : Addr} {depth : Nat}
    (pn : SlotModel.FsRun.Paths.PathNumber rr) (ordinary : rr ≠ 19)
    (route : Route 0x2082af land rr depth)
    (jump : TailCall land (SlotModel.SysTransition.handler rr.toNat))
    (body : PathBody rr BodyTick) : RegularCut rr := by
  have range : rr.toNat < 36 := by
    rcases pn with h | h | h | h <;> subst h <;> decide
  intro w e sig b j i n ip l entry call nr lt user
  refine capCut (r := SlotModel.FsRun.Paths.eacces) BodyTick range ordinary route jump ?_
    (SlotModel.FsRun.Paths.deniedCost_pos rr) (fun hit => (BodyTick.check hit).2.priv) body entry call nr lt user
  intro s j i ip x o nr cap
  have d := SlotModel.FsRun.VisitMkdir.Framed.deniedAnswer o (nr.symm ▸ pn) cap
  rw [nr] at d
  exact d

theorem mkdirCut : RegularCut 12 :=
  pathCut (.inl rfl) (by decide) routeMkdir tail208482
    (fun src call pre ent hist fresh hd mt ae rd kc hm =>
      SlotModel.FsRun.Paths.VisitMkdir.mkdirBodyF src call pre ent hist fresh hd mt ae rd kc hm)

theorem rmdirCut : RegularCut 13 :=
  pathCut (.inr (.inl rfl)) (by decide) routeRmdir tail208388
    (fun src call pre ent hist fresh hd mt ae rd kc hm =>
      SlotModel.FsRun.Paths.Remove.bodyF .rmdir src call pre ent hist fresh hd mt ae rd kc hm)

theorem unlinkCut : RegularCut 14 :=
  pathCut (.inr (.inr (.inl rfl))) (by decide) routeUnlink tail20846a
    (fun src call pre ent hist fresh hd mt ae rd kc hm =>
      SlotModel.FsRun.Paths.Remove.bodyF .unlink src call pre ent hist fresh hd mt ae rd kc hm)

theorem renameCut : RegularCut 15 :=
  pathCut (.inr (.inr (.inr rfl))) (by decide) routeRename tail20842c
    (fun src call pre ent hist fresh hd mt ae rd kc hm =>
      SlotModel.FsRun.Rename.renameBody src call pre ent hist fresh hd mt ae rd kc hm)

open SlotModel.FsRun.VisitChmod (RowStep chmodDenied chmodRowBodyF)
open SlotModel.FsRun.FamilyFiles (DentsVisit dentsDenied dentsBodyF)

theorem chmodCut : RegularCut 10 :=
  capCut (rr := 10) (r := 0xfffffffffffffff3) RowStep
    (by decide) (by decide) SlotModel.FsRun.VisitChmod.Framed.Safe.routeChmod
    SlotModel.FsRun.VisitChmod.Framed.Safe.tail20831a
    (fun o nr cap => chmodDenied o nr cap) (by decide)
    (fun hit => (RowStep.check hit).2.priv)
    (fun src call pre ent hist fresh hd mt ae rd kc hm =>
      chmodRowBodyF src call pre ent hist fresh hd mt ae rd kc hm)

theorem getdentsCut : RegularCut 11 :=
  capCut (rr := 11) (r := 0xfffffffffffffff3)
    (dcost := 162 + ((9 + 10) + (2 + (4 + 14)))) DentsVisit
    (by decide) (by decide) SlotModel.FsRun.FamilyFiles.Framed.Safe.routeGetdents64
    SlotModel.FsRun.FamilyFiles.Framed.Safe.tail2083d2
    (fun o nr cap => dentsDenied o nr cap) (by decide)
    (fun hit => hit.2.1.2.2.2.2.1.priv)
    (fun src call pre ent hist fresh hd mt ae rd kc hm =>
      dentsBodyF src call pre ent hist fresh hd mt ae rd kc hm)

end Kernel.Proofs.Direct.ProcessSwitch
