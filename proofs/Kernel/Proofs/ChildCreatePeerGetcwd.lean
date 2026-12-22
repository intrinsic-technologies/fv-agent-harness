import Kernel.Proofs.ChildCreatePeerFstat

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VisitGetcwd
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  (AllowedEntry CopyContext ResolveInputs resolveInputs allowedEntry)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall PidStep)
open Kernel.Proofs.Direct.SlotModel.ProcessRun (GetcwdCopyAt copiedAt GetcwdCopied lenNat)
open Kernel.Proofs.Direct.ProcessRun (entryAddr fieldAddr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {j k l t n : Nat} {i : Fin 16} {ip np : Addr}
  {x y : View} {Q : View → Prop}

private theorem finishTables (seg : SegEnd w e sig b l h t c) (out : Back (view h) (view c)) :
    (EndAt w e sig b l h t c ∧ Result (view c).regs[0]) ∧
      Frame Direct.FsRun.TableBytes h.cpu.external c.cpu.external :=
  ⟨Back.finish seg out,out.keep.mono fun _ hp => .inr hp.records⟩

private theorem childCopyReturn (he : EnvValid c6iMetalLayout e)
    (seg : SegEnd w e sig b l h k a) (ctx : CopyContext w e i a) (slot : i ≠ 0)
    (hm : restricted w a.cpu.external) (back : UserRun.TrapBacked a.cpu.external)
    (fr : Frame KeepRec (view h).ram (view a).ram)
    (copy : GetcwdCopyAt (view h).regs np (view a)) (proc : (view h).regs[7] = entryAddr i) :
    ∃ m, Resume.PlanCost e sig (BodyTick w e sig b i) m k a (fun t c =>
      (EndAt w e sig b l h t c ∧ Result (view c).regs[0]) ∧
      Frame Direct.FsRun.TableBytes h.cpu.external c.cpu.external) := by
  obtain ⟨m,path⟩ := copySegment (k := k) (sig := sig) b he ctx seg.kernel slot hm back copy proc
  refine ⟨m+(3+8),path.bind ?_⟩
  rintro t c ⟨second,z,rz,memz,pcz,regsz⟩
  let z' : View := ⟨z.pc,z.regs,(view c).flags,z.ram⟩
  have cp := copiedAt copy rz
  have cp' : GetcwdCopied (view h).regs (0x100 - np) z.regs[0] z' :=
    ⟨cp.pc,cp.sp,cp.value,cp.len,cp.saves⟩
  have mtz : Matches z' (view c) := ⟨pcz,regsz,rfl,memz⟩
  have keep : Frame KeepRec (view h).ram z'.ram := fr.trans (rz.frame.mono fun _ hq => copyKeep hq)
  refine (follow (k := t) b i he second.ready second.kernel (Framed.getcwdCopiedReturn cp') mtz).weaken ?_
  rintro u d ⟨third,v,⟨_,ans,unwind⟩,mt⟩
  refine finishTables ((seg.trans second).trans third)
    ((fromUnwind (x := view h) unwind ?_ ?_).transfer mt)
  · rw [ans.ram]
    exact keep
  · rw [ans.value]
    exact copyAnswerRax _ _ (by rw [lenNat np copy.bound]; omega)

theorem childGetcwdBody (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (rd : Ready w e h) (kc : KernelState h) (kp : Kept a h)
    (hm : restricted w h.cpu.external) (fresh : SysTransition.Fresh i (view a) y)
    (hd : SysTransition.Handler y 17 0x200cae x) (mt : Matches x (view h)) :
    ∃ m, Resume.PlanCost e sig (BodyTick w e sig b i) m l h (fun t c =>
      (EndAt w e sig b l h t c ∧ Result (view c).regs[0]) ∧
      Frame Direct.FsRun.TableBytes h.cpu.external c.cpu.external) := by
  have info (cap : memLoad (view h).ram (fieldAddr i 708) 32 ≠ 0) :
      AllowedEntry i (view h) ∧ ResolveInputs w e i h := by
    have inp := ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
    have eq : memLoad (view h).ram (fieldAddr i 708) 32 =
        (Direct.ProcessRun.field (traceWith e sig b j) i Direct.ProcessRun.lm.procFsCapOff).toBitVec := by
      rw [mt.mem.load (n := 32) inp,hd.mem,
        fresh.afterPush.frame.load (n := 32) (ProcessRun.call_outside_field i (off := 708) (by decide) (by decide))]
      exact (ent.frame.load inp).trans (Direct.ProcessRun.field_load _ i (off := 708) (by decide))
    have allow := allowedEntry src ent fresh hd mt (fun z => cap (eq.trans (congrArg UInt32.toBitVec z)))
    exact ⟨allow,resolveInputs src call pre ent hist fresh hd mt allow (.zero _ _) (.refl _) rd⟩
  have pc : (view h).pc = 0x204e80 := mt.pc.trans hd.pc
  have proc : (view h).regs[7] = entryAddr i := by
    rw [mt.regs]
    exact (hd.keep 7 (by decide) (by decide)).trans fresh.proc
  have sp : x.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans fresh.spAt
  have ret := hd.word
  rw [sp] at ret
  obtain ⟨n,path⟩ := walkFilter (sig := sig) (l := l) b call.env rd kc pc proc (by rw [mt.regs,sp])
    ((mt.mem.load (by direct_bounds)).trans ret) (fun cap => ⟨(info cap).1,(info cap).2.parents⟩)
  refine (RunGuardCold.Cost.bindVariable (S := fun t c =>
    (EndAt w e sig b l h t c ∧ Result (view c).regs[0]) ∧
    Frame Direct.FsRun.TableBytes h.cpu.external c.cpu.external)
    path ?_).elim fun _ p => ⟨_,p⟩
  rintro t c ⟨seg,_,out⟩
  rcases out with done | ⟨cap,fr,np,copy⟩
  · exact ⟨0,.here (finishTables seg done)⟩
  have hm' := seg.body.fold (fun _ z => restricted w z.cpu.external) hm
    fun _ _ _ _ prev _ hit => prev.frame ((hit.park rd.world).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
  have mem := KernelChecked.memory (hist.map fun _ _ _ _ _ s => s.1.kernel)
    ent.selected.ready rd kp ent.selected.memory
  obtain ⟨allowed,inputs⟩ := info cap
  exact childCopyReturn call.env seg (copyContext inputs.context seg fr) allowed.slot hm'
    (seg.memory mem).trap fr copy proc

end Kernel.Proofs.Direct.SlotModel.VisitGetcwd

namespace Kernel.Proofs.Direct.ChildCreate
open ProcessSwitch (handlerEntry byUser approachAnswer Approach)
open SlotModel.Schedule (stateWord)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (finishAt)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j l n t : Nat} {i : Fin 16} {ip : Addr}

private theorem getcwdReply (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 17)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m d, j < m ∧ m ≤ l ∧ Approach w e sig b m d ∧
      Frame ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external ∧
      ∀ q, Exclusive (traceWith e sig b j) q → Exclusive d q := by
  have ev := handlerEntry entry
  obtain ⟨_,front⟩ := RunGuardCold.Fresh.VisitRead.entryPlan ev call (cost := 185)
    (fun o => SlotModel.VisitGetcwd.Framed.routedGetcwd o nr)
  obtain ⟨u,h,lu,ul,span,atH,_,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    byUser front (fun s => s.priv) rfl entry.here.covered lt user
  rw [nr] at hd
  obtain ⟨_,plan⟩ := SlotModel.VisitGetcwd.childGetcwdBody ev.src call pre ent hist rd kc kp hm
    fresh hd mt
  have cov := (ev.cut span).covered
  obtain ⟨t,c,ut,tl,path,atC,⟨en,value⟩,bodyFrame⟩ := byUser plan
    (fun s => (SlotModel.VisitGetcwd.BodyTick.quiet entry.here.boot.1 s).priv) atH cov ul user
  have rp := finishAt ev.src call pre ent hist rd kp dk fresh hd mt en
  have start : Frame FsRun.TableBytes (traceWith e sig b j).cpu.external a.cpu.external :=
    ent.frame.mono fun _ hp => hp.records.input
  have frontFrame : Frame FsRun.TableBytes a.cpu.external h.cpu.external :=
    (RunGuardCold.Fresh.toEntry fresh hd mt).mono fun _ hp => ⟨hp.records.input,hp.call i⟩
  exact nonblockingTables entry call rp value.nonblocking atC (path.traced atH cov).1 (by omega) tl user
    ((start.trans frontFrame).trans bodyFrame)

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees
open SlotModel.Schedule (stateWord)
open ProcessView (link)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem Exclusive.getcwdVisit {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {p q : Fin 16} {d j : Nat} (keep : ApproachExclusive)
    (hb : Booted pin w e b) (cov : CoveredPrefix e sig b j) (lt : d < j)
    (call : ProcessView.Call pin (traceWith e sig b) p d)
    (nr : (traceWith e sig b d).cpu.GPR[0].toNat = 17)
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
  obtain ⟨_,x,lo,hi,step,roles,kept⟩ := getcwdReply ent issued (BitVec.eq_of_toNat_eq nr) lt stop
  have state : stateWord x.cpu.external 1 = 1 :=
    (roles.load (n := 32) (ProcessRun.role_inside 1 (off := 688) (by decide) (by decide))).trans run
  exact Exclusive.throughApproach keep step state lo hi cov user gap live (kept q old)

end Kernel.Proofs.Direct.ChildCreate
