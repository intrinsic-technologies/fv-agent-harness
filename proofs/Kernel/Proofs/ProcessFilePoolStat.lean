import Kernel.Proofs.ProcessFilePoolChmod
import Kernel.Proofs.ProcessFilePoolStatFollow
import Kernel.Proofs.ProcessOutsideStat

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool.Stat
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel SlotModel.FsRun.FamilyFiles
open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open RunGuardCold.Fresh (HistKept)
open Direct.LoaderBoundary (AvoidCert)
open Direct.ProcessOutside (ResolvePrefix)
open Direct.ProcessOutside.Stat (resolveAt)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {i : Fin 16} {l k j n nr : Nat} {ip : Addr} {x y : View}

theorem raw {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {a c : PlatformState} {k : Nat} {i : Fin 16} {o : StepObs} (h : Raw w e sig i k a c o) :
    OutRaw w e sig i k a c o := by
  obtain ⟨⟨⟨trace,⟨info,avoid⟩,skip,mx⟩,ctrl⟩,rx⟩ := h
  exact ⟨⟨⟨trace,⟨info,fun p v mem hp => avoid p v mem (.inl hp)⟩,skip,mx⟩,ctrl⟩,rx⟩

theorem front (resolve : ResolvePrefix)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y nr 0x200cae x)
    (mt : Matches x (view h)) (entry : AllowedEntry i (view h))
    (pc : (view h).pc = 0x204250) (rd : SlotModel.Ready w e h)
    (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig Step cost l h (StatAt w e sig b i l h) := by
  have handler : KernelHandler w e sig := kernelHandler call.env
  have start := follow (b := b) (k := l) handler rd kc (AvoidCert.atPc pc
    (ProcessOutside.Stat.Cert.statCall (view h).regs (view h).flags (view h).ram i entry.proc entry.sp entry.cap))
  suffices ∃ m, Resume.PlanCost e sig Step (14+m) l h (StatAt w e sig b i l h) by
    obtain ⟨m,path⟩ := this
    exact ⟨14+m,by omega,path⟩
  apply RunGuardCold.Cost.bindVariable start
  rintro t c ⟨steps,first,z,inv,rel⟩
  have out := inv.transfer rel
  have ctx := resolveInputs src call pre ent hist fresh hd mt entry steps out.frame first.ready
  have hc := filesRestricted first rd.world hm
  obtain ⟨p,_,middle⟩ := resolveAt (t := t) resolve handler entry out ctx first.kernel hc
  refine ⟨p,(middle.map (Q := Step) fun _ _ _ _ _ hit => resolveFrame rd.world hit).weaken ?_⟩
  intro u d linked
  have result := linked.original
  have second := resolveSegEnd b rd.world hc result
  obtain ⟨v,post,matchR⟩ := result.result
  have ready := out.resolved entry.ret post matchR
  have fr : Frame (fun p => Inputs p ∧ ¬ Scratch p) (view c).ram (view d).ram :=
    fun p hp => (ready.frame p hp).trans (out.frame p hp).symm
  exact ⟨first.trans second,ctx.context.after second fr,result.memory,ready⟩

end Kernel.Proofs.Direct.ProcessFilePool.Stat

set_option maxRecDepth 32000
set_option maxHeartbeats 7000000

copy_replay Kernel.Proofs.FilePoolStat [
  Kernel.Proofs.Direct.ProcessOutside.Stat.Step =>
    Kernel.Proofs.Direct.ProcessFilePool.Stat.Step,
  Kernel.Proofs.Direct.ProcessOutside.Stat.Keep =>
    Kernel.Proofs.Direct.ProcessFilePool.Stat.Keep,
  Kernel.Proofs.Direct.ProcessOutside.Stat.offStack =>
    Kernel.Proofs.Direct.ProcessFilePool.Stat.offStack,
  Kernel.Proofs.Direct.ProcessOutside.Stat.low =>
    Kernel.Proofs.Direct.ProcessFilePool.Stat.low,
  Kernel.Proofs.Direct.ProcessOutside.Stat.Raw =>
    Kernel.Proofs.Direct.ProcessFilePool.Stat.Raw,
  Kernel.Proofs.Direct.ProcessOutside.Stat.raw =>
    Kernel.Proofs.Direct.ProcessFilePool.Stat.raw,
  Kernel.Proofs.Direct.ProcessOutside.Stat.pause =>
    Kernel.Proofs.Direct.ProcessFilePool.Stat.pause,
  Kernel.Proofs.Direct.ProcessOutside.Stat.frame =>
    Kernel.Proofs.Direct.ProcessFilePool.Stat.frame,
  Kernel.Proofs.Direct.ProcessOutside.Stat.follow =>
    Kernel.Proofs.Direct.ProcessFilePool.Stat.follow,
  Kernel.Proofs.Direct.ProcessOutside.Stat.front =>
    Kernel.Proofs.Direct.ProcessFilePool.Stat.front
] in Kernel.Proofs.Direct.ProcessOutside.Stat.descriptor
  Kernel.Proofs.Direct.ProcessOutside.Stat.pathname

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.FilePoolStat.Kernel.Proofs.Direct.ProcessOutside.Stat (descriptor pathname)
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem statRow (schedule : AnswerSchedule) : Row (fun r => r = 7 ∨ r = 8 ∨ r = 9) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t ent call ok cov part _ fd ob inode held
  obtain ⟨l,jl,hl,before,k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ :=
    entered (num := ProcessView.nr (traceWith e sig b) j) ent call rfl (by omega) part
  have path : ∃ cost, 0 < cost ∧ Resume.PlanCost e sig Stat.Step cost l (traceWith e sig b l)
      (SlotModel.FsRun.FamilyFiles.StatEnd w e sig b l (traceWith e sig b l)) := by
    rcases ok with file | name
    · rw [file] at hd
      exact descriptor ent.src call pre src hist fresh hd mt rd kc kp hm
    have pc : (view (traceWith e sig b l)).pc = 0x204250 := by
      rw [mt.pc,hd.pc]
      rcases name with small | big
      · rw [small]; rfl
      · rw [big]; rfl
    exact pathname ProcessOutside.resolvePrefix ent.src call pre src hist fresh hd mt pc rd kc hm
  obtain ⟨cost,pos,run⟩ := path
  obtain ⟨r,c,lo,hi,body,atC,en,nb⟩ :=
    ProcessSwitch.byUser run (fun hit => hit.1) rfl (cov.mono hl) hl part.user
  subst c
  have middle : Keeps (traceWith e sig b) l r := by
    obtain ⟨_,_,ticks⟩ := body.traced rfl (cov.mono hl)
    exact keepsOfFrames fun q low high => (ticks q low high).2
  have rp := RunGuardCold.Fresh.finishAt ent.src call pre src hist rd kp dk fresh hd mt en
  have after : Keeps (traceWith e sig b) r t :=
    nonblocking schedule ent call (ProcessOutside.Stat.wide ent call rp) nb (by omega) hi cov part
  exact before.trans (Keeps.trans middle after (by omega)) jl held

end Kernel.Proofs.Direct.ProcessFilePool
