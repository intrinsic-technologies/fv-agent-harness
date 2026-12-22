import Kernel.Proofs.ProcessSwitchImagePathRoute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.Path
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (field lm)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open SlotModel.FsRun.FamilyFiles (AllowedEntry allowedEntry StatEnd dentsBodyPath)
open SlotModel.FsRun.VisitMkdir.Framed (routedFile)
open SlotModel.SysTransition.Driver.Framed.Safe
  (TailCall routeMkdir routeRmdir routeUnlink routeRename tail208482 tail208388 tail20846a tail20842c)
open RunGuardCold.Fresh (HistKept finishAt)
open Assembly.Slice (LaterUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 680000
set_option pp.structureInstances false

private def Body (rr : Addr) : Prop :=
  ∀ {w e sig b j n i ip k a l h y x},
    LaterUser w e sig b j (traceWith e sig b j) i → IssuedCall w e sig b j i n ip →
    Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a →
    AtDispatchEntry w e sig b j i ip k a →
    Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h →
    SlotModel.SysTransition.Fresh i (view a) y →
    SlotModel.SysTransition.Handler y rr.toNat 0x200cae x → Matches x (view h) →
    AllowedEntry i (view h) → SlotModel.Ready w e h → SlotModel.KernelState h →
    restricted w h.cpu.external →
    ∃ cost, Resume.PlanCost e sig (Step w e sig i) cost l h (StatEnd w e sig b l h)

private theorem pathBody {rr : Addr}
    {B : InitialWorld → PlatformEnv → SignalSchedule → PlatformState → Check}
    (body : PathBody rr B)
    (project : ∀ {w e sig b i k a c o}, B w e sig b k a c o → Step w e sig i k a c o) :
    Body rr := by
  intro w e sig b j n i ip k a l h y x src call pre ent hist fresh hd mt ae rd kc hm
  obtain ⟨cost,_,plan⟩ := body src call pre ent hist fresh hd mt ae rd kc hm
  exact ⟨cost,(plan.map (Q := Step w e sig i) fun _ _ _ _ _ hit => project hit).weaken
    fun out => ⟨out.1,out.2.1⟩⟩

private theorem capability {rr land r : Addr} {depth dcost : Nat}
    (inRange : rr.toNat < 36) (ordinary : rr ≠ 19)
    (route : SlotModel.SysTransition.Driver.Framed.Safe.Route 0x2082af land rr depth)
    (jump : TailCall land (SlotModel.SysTransition.handler rr.toNat))
    (deny : ∀ {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View},
      SlotModel.SysTransition.Origin s j i ip x → regRax (s j).cpu = rr →
      field (s j) i lm.procFsCapOff = 0 →
      SlotModel.SysTransition.Driver.Framed.Safe.Proof dcost x (SlotModel.SysTransition.Answer i x r))
    (dpos : 0 < dcost) (body : Body rr) : Route rr := by
  intro w e sig b j i n ip l entry call nr lt stop
  by_cases cap : field (traceWith e sig b j) i lm.procFsCapOff = 0
  · obtain ⟨_,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
      fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env (deny ent.origin nr cap)
    exact (denied entry call (by omega) plan lt stop).cut
  obtain ⟨_,head⟩ := front entry call (cost := 162+((9+depth)+2))
    fun o => routedFile o nr inRange ordinary route jump
  obtain ⟨u,h,lo,ul,span,atH,hm,k,a,pre,ent,hist,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    beforeStop head (fun s => s) rfl entry.here.covered lt stop
  rw [nr] at hd
  obtain ⟨_,plan⟩ := body entry.src call pre ent hist fresh hd mt
    (allowedEntry entry.src ent fresh hd mt cap) rd kc hm
  have cov := (span.traced (b₀ := b) rfl entry.here.covered).1
  obtain ⟨t,c,ut,tl,path,_,out,nb⟩ := beforeStop plan (fun s => s) atH cov ul stop
  have rp := finishAt entry.src call pre ent hist rd kp dk fresh hd mt out
  exact nonblocking entry call rp nb (span.trans path) (by omega) tl stop

open SlotModel.FsRun.FamilyFiles.VisitStatPath (deniedAnswerF vStatBodyL)

private theorem stat {rr : Addr} {depth : Nat}
    (low : rr.toNat < 36) (ordinary : rr ≠ 19)
    (route : SlotModel.SysTransition.Driver.Framed.Safe.Route 0x2082af 0x20843e rr depth)
    (land : SlotModel.SysTransition.handler rr.toNat = 0x204250) : Route rr := by
  refine capability (r := 0xfffffffffffffff3)
    (dcost := 162 + ((9 + depth) + (2 + (4 + 14)))) low ordinary route
    (by rw [land]; exact SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed.Safe.tail20843e)
    (fun o nr cap => deniedAnswerF o nr low route cap) (by omega) ?_
  intro w e sig b j n i ip k a l h y x src call pre ent hist fresh hd mt ae rd kc hm
  have pc : (view h).pc = 0x204250 := mt.pc.trans (hd.pc.trans land)
  obtain ⟨cost,_,plan⟩ := vStatBodyL src call pre ent hist fresh hd mt ae pc rd kc hm
  exact ⟨cost,(plan.map (Q := Step w e sig i) fun _ _ _ _ _ hit => .stat hit).weaken
    fun out => out.1⟩

theorem stat8 : Route 8 :=
  stat (rr := 8) (by decide) (by decide) SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed.Safe.routeStat rfl

theorem stat9 : Route 9 :=
  stat (rr := 9) (by decide) (by decide) SlotModel.FsRun.FamilyFiles.VisitStatPath.Framed.Safe.routeLstat rfl

open SlotModel.FsRun.VisitChmod (RowStep chmodDenied chmodRowBodyF)

theorem chmod : Route 10 :=
  capability (rr := 10) (r := 0xfffffffffffffff3)
    (by decide) (by decide) SlotModel.FsRun.VisitChmod.Framed.Safe.routeChmod
    SlotModel.FsRun.VisitChmod.Framed.Safe.tail20831a
    (fun o nr cap => chmodDenied o nr cap) (by decide)
    (pathBody (B := RowStep)
      (fun src call pre ent hist fresh hd mt ae rd kc hm =>
        chmodRowBodyF src call pre ent hist fresh hd mt ae rd kc hm)
      (fun s => .row s))

theorem getdents : Route 11 := by
  refine capability (rr := 11) (r := 0xfffffffffffffff3)
    (dcost := 162 + ((9 + 10) + (2 + (4 + 14))))
    (by decide) (by decide) SlotModel.FsRun.FamilyFiles.Framed.Safe.routeGetdents64
    SlotModel.FsRun.FamilyFiles.Framed.Safe.tail2083d2
    (fun o nr cap => SlotModel.FsRun.FamilyFiles.dentsDenied o nr cap) (by decide) ?_
  intro w e sig b j n i ip k a l h y x src call pre ent hist fresh hd mt ae rd kc hm
  obtain ⟨cost,_,plan⟩ := dentsBodyPath src call pre ent hist fresh hd mt ae rd kc hm
  exact ⟨cost,(plan.map (Q := Step w e sig i) fun _ _ _ _ _ hit => .directory hit).weaken
    fun out => ⟨out.1,out.2.1⟩⟩

open SlotModel.FsRun.Paths (BodyTick)

private theorem mutate {rr land : Addr} {depth : Nat}
    (pn : SlotModel.FsRun.Paths.PathNumber rr) (ordinary : rr ≠ 19)
    (route : SlotModel.SysTransition.Driver.Framed.Safe.Route 0x2082af land rr depth)
    (jump : TailCall land (SlotModel.SysTransition.handler rr.toNat))
    (body : PathBody rr BodyTick) : Route rr := by
  have range : rr.toNat < 36 := by
    rcases pn with h | h | h | h <;> subst h <;> decide
  intro w e sig b j i n ip l entry call number lt stop
  refine capability (r := SlotModel.FsRun.Paths.eacces) range ordinary route jump ?_
    (SlotModel.FsRun.Paths.deniedCost_pos rr) (pathBody body fun s => .body s)
    entry call number lt stop
  intro s j i ip x o nr cap
  have d := SlotModel.FsRun.VisitMkdir.Framed.deniedAnswer o (nr.symm ▸ pn) cap
  rw [nr] at d
  exact d

theorem mkdir : Route 12 :=
  mutate (.inl rfl) (by decide) routeMkdir tail208482
    (fun src call pre ent hist fresh hd mt ae rd kc hm =>
      SlotModel.FsRun.Paths.VisitMkdir.mkdirBodyF src call pre ent hist fresh hd mt ae rd kc hm)

theorem rmdir : Route 13 :=
  mutate (.inr (.inl rfl)) (by decide) routeRmdir tail208388
    (fun src call pre ent hist fresh hd mt ae rd kc hm =>
      SlotModel.FsRun.Paths.Remove.bodyF .rmdir src call pre ent hist fresh hd mt ae rd kc hm)

theorem unlink : Route 14 :=
  mutate (.inr (.inr (.inl rfl))) (by decide) routeUnlink tail20846a
    (fun src call pre ent hist fresh hd mt ae rd kc hm =>
      SlotModel.FsRun.Paths.Remove.bodyF .unlink src call pre ent hist fresh hd mt ae rd kc hm)

theorem renameFile : Route 15 :=
  mutate (.inr (.inr (.inr rfl))) (by decide) routeRename tail20842c
    (fun src call pre ent hist fresh hd mt ae rd kc hm =>
      SlotModel.FsRun.Rename.renameBody src call pre ent hist fresh hd mt ae rd kc hm)

end Kernel.Proofs.Direct.ProcessSwitch.Path
