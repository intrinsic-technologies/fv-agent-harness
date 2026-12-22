import Kernel.Proofs.ProcessOutMkdirResolve
import Kernel.Proofs.ProcessOutMkdirZero
import Kernel.Proofs.ProcessOutsideHandler
import Kernel.Proofs.FsRecoverySysClosePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open SlotModel.FsRun.FamilyFiles (AllowedEntry allowedEntry resolveInputs)
open RunGuardCold.Fresh (HistKept EndAt Replied RepliedW FreshKeepW)
open ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {j k l t n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

namespace Mkdir

theorem body (clear : ClearFrames) (resolve : ResolvePrefix)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y 12 0x200cae x)
    (mt : Matches x (view h)) (entry : AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (Step w e sig) (17+cost) l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      Surviving e sig l h t c) := by
  have initial : FsRun.RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => hp.input)
  have tables : Frame FsRun.TableBytes a.cpu.external h.cpu.external :=
    (RunGuardCold.Fresh.toEntry fresh hd mt).mono fun _ hp =>
      ⟨hp.records.input,SlotModel.FsRecovery.SysClose.tables_outside hp i⟩
  have old := initial.fields tables fun p lo hi _ =>
    rd.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  have pc : (view h).pc = 0x2045f0 := mt.pc.trans hd.pc
  have handler : SlotModel.KernelHandler w e sig := SlotModel.kernelHandler call.env
  have first := records (k := l) b handler rd kc hm (.refl _) (LoaderBoundary.AvoidCert.atPc pc
    (Kernel.Proofs.OutMkdirScan.Kernel.Proofs.PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirEnter
      (view h).regs (view h).flags (view h).ram i entry.proc entry.sp entry.cap))
  apply RunGuardCold.Cost.bindVariable first
  rintro t c ⟨steps,front,mem,frames,z,out,rel⟩
  have inputs := resolveInputs src call pre ent hist fresh hd mt entry steps
    (out.scratch rel) front.ready
  obtain ⟨r,tail⟩ := lookup (k := t) clear resolve out rel old entry.uid entry.ret b handler
    inputs front.kernel mem
  refine ⟨r,tail.weaken ?_⟩
  rintro u d ⟨rest,result,unchanged⟩
  exact ⟨result.result.endAt (front.trans rest),result.result.value,
    fun q hq live => (whole frames hq).trans (unchanged q hq live)⟩

theorem wide (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip) (rp : Replied w e sig b j i ip t c) :
    RepliedW w e sig b j i ip t c := by
  obtain ⟨k,u,pre,ent,path,desc,frame,kp,dk,same,mx,words⟩ := rp.route
  have keep := frame.mono (Q := FreshKeepW i) fun _ hp => hp.1
  exact ⟨⟨k,u,pre,ent,path.map (fun _ _ _ _ _ hit => .inl hit),desc,keep,kp,dk,mx,words⟩,
    rp.reply,rp.top,rp.state,rp.ready,rp.kernel,rp.memory,rp.prior,rp.tables,rp.io,rp.dma,
    RunGuardCold.Fresh.channelsOf src call pre ent path keep same,
    RunGuardCold.Fresh.fixedOf src call pre ent path same⟩

theorem permitted (resolve : ResolvePrefix) : Permitted := by
  intro w e sig b j i n ip l h physical call arrived cap
  obtain ⟨k,a,pre,ent,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  have allowed := allowedEntry physical.src ent fresh hd mt cap
  obtain ⟨m,run⟩ := body clearFrames resolve physical.src call pre ent hist
    fresh hd mt allowed rd kc hm
  refine ⟨m,(run.map (Q := SlotModel.FsRun.Resolve.CallTickS w e sig)
    fun _ _ _ _ _ hit => hit.2).weaken ?_⟩
  rintro t c ⟨en,nb,frames⟩
  have reply := RunGuardCold.Fresh.finishAt physical.src call pre ent hist rd kp dk fresh hd mt en
  exact ⟨wide physical.src call reply,nb,frames⟩

end Mkdir

theorem mkdirRow (enter : Enter) (deny : Deny) (reply : WideReply)
    (resolve : ResolvePrefix) : MkdirRow := by
  intro w e sig b j i n ip t physical call num cov lt
  change (regRax (traceWith e sig b j).cpu).toNat = 12 at num
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact deny physical call (by rw [num]; unfold CheckedNumber; decide) cap lt
  rcases enter physical call num (by decide) lt with early | ⟨l,lo,hi,keep,arrived⟩
  · exact .inl early
  obtain ⟨k,a,pre,ent,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  have allowed := allowedEntry physical.src ent fresh hd mt cap
  obtain ⟨m,run⟩ := Mkdir.body clearFrames resolve physical.src call pre ent hist
    fresh hd mt allowed rd kc hm
  rcases run.history.toPrefix t (Nat.le_of_lt hi) with
    ⟨u,c,steps,ut,_,elapsed,en,nb,_⟩ | ⟨c,steps⟩
  · have actual := (steps.traced rfl (cov.mono (Nat.le_of_lt hi))).2.1
    have rp := RunGuardCold.Fresh.finishAt physical.src call pre ent hist rd kp dk fresh hd mt en
    have frame := Update.trans keep (Mkdir.span steps)
    subst c
    exact reply physical call (Mkdir.wide physical.src call rp) nb (by omega) ut frame
  · have actual := (steps.traced rfl (cov.mono (Nat.le_of_lt hi))).2.1
    subst c
    exact .inl (Update.trans keep (Mkdir.span steps))

end Kernel.Proofs.Direct.ProcessOutside
