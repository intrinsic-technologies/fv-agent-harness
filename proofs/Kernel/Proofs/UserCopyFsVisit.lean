import Kernel.Proofs.UserCopyFreshEntry
import Kernel.Proofs.UserCopyFsReply
import Kernel.Proofs.UserCopyFsDenied
import Kernel.Proofs.VisitWriteFreshLocalAnswer
import Kernel.Proofs.FsSyscallOpenQueueCap
import Kernel.Proofs.NicAdminChdirQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitMkdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (field lm)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open SlotModel.FsRun.FamilyFiles (AllowedEntry allowedEntry)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (FilterBytes HistKeptF)
open RunGuardCold.Fresh (HistKept EndAt EndAtW EndAtCwd Replied RepliedW RepliedCwd finishAt finishAtW finishAtCwd FreshKeepW)
open NetRun.DenialVisit (DebugProtection PhysicalEntry PhysicalTick PassiveEffects
  VisitInvariant ServiceVisits QueueRow QueueCut passivePlanKeep prefixVisitEffects transferHeld)
open SlotModel.SysTransition.Driver.Framed (Prefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j m k : Nat} {i : Fin 16} {B : Check} {V : Resume.Post}
    {a c : PlatformState} {o : StepObs}

open CopyGuard (WithSite WithBoundary)

theorem visitPlanKeepU (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (db : DebugProtection w e sig b)
    (path : Resume.PlanCost e sig (WithBoundary e sig b (VisitTick B w e sig)) m (j+1) (traceWith e sig b (j+1)) V)
    (check : ∀ {k a c o}, B k a c o →
      StrongTick w e sig b k a c o ∧ RunService.GuardedCpu w e sig k a c o)
    (effects : ∀ {k}, Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      B k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) →
      PassiveEffects VisitInvariant w e sig b k) :
    Resume.PlanCost e sig (fun k a c o => PhysicalTick VisitInvariant w e sig b k a c o ∧
      WithBoundary e sig b (VisitTick B w e sig) k a c o) m (j+1) (traceWith e sig b (j+1)) V := by
  have hb := entry.here.boot
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨dev,reg⟩ := entry.src.user.system.device.covered hb chk
    entry.here.covered entry.src.registered
  refine passivePlanKeep hb entry.here.covered dev reg entry.balance entry.calibrated
    entry.current.1 path ?_ ?_
  · intro k a c o hit
    rcases hit.1 with (pre | leaf) | body
    · have p := Prefix.passive (b := b) hb.1 pre
      exact ⟨p.2.1,p.1⟩
    · exact NetRun.DenialVisit.RowLeaf.checked hb.1 leaf
    · exact check body
  intro k _ _ edge hit
  rcases hit.1 with (pre | leaf) | body
  · exact prefixVisitEffects hb db edge pre
  · exact NetRun.DenialVisit.RowLeaf.visitEffects hb edge leaf
  · exact effects edge body

def BodyReturn (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (l : Nat) (h : PlatformState) : Resume.Post :=
  fun t c =>
    (EndAt w e sig b l h t c ∨
      (EndAtW w e sig b i l h t c ∧ (∃ owner, FsRun.Channels (traceWith e sig b) t owner) ∧
        ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) t) ∨
      EndAtCwd w e sig b i l h t c) ∧
    (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ Frame FilterBytes h.cpu.external c.cpu.external

def AnswerReady (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post :=
  fun t c =>
    (Replied w e sig b j i ip t c ∨ RepliedW w e sig b j i ip t c ∨
      RepliedCwd w e sig b j i ip t c) ∧
    (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
    Frame FilterBytes (traceWith e sig b j).cpu.external c.cpu.external

def AnswerEnd (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) : Resume.Post :=
  fun t c => FinalW w e sig b j i t c ∨ VisitChdir.FinalCwd w e sig b j i t c

variable {n : Nat} {ip : Addr}

theorem allowedPlanU {rr : Addr} (call : IssuedCall w e sig b j i n ip)
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (nr : regRax (traceWith e sig b j).cpu = rr) (small : rr.toNat < 34)
    (cap : field (traceWith e sig b j) i lm.procFsCapOff ≠ 0)
    (priv : ∀ {t a c o}, B t a c o → a.cpu.CPL = 0)
    (body : ∀ {k a l h y x},
      Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a →
      AtDispatchEntry w e sig b j i ip k a →
      Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h →
      SlotModel.SysTransition.Fresh i (view a) y →
      SlotModel.SysTransition.Handler y rr.toNat 0x200cae x → Matches x (view h) →
      AllowedEntry i (view h) → SlotModel.Ready w e h → SlotModel.KernelState h →
      restricted w h.cpu.external →
      ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (WithSite e sig i B) cost l h
        (BodyReturn w e sig b i l h)) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (WithBoundary e sig b (VisitTick B w e sig)) cost
      (j+1) (traceWith e sig b (j+1)) (AnswerEnd w e sig b j i) := by
  have hw := p.boot.1
  have pos : 0 < CopyGuard.Dispatch.freshCost rr.toNat := by
    unfold CopyGuard.Dispatch.freshCost
    omega
  obtain ⟨c0,front⟩ := CopyGuard.frontPlanOf (cost := CopyGuard.Dispatch.freshCost rr.toNat)
    call ⟨by rw [nr]; exact small,by rw [nr]⟩
  have head := front.history.map (Q := WithBoundary e sig b (VisitTick B w e sig))
    fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩
  obtain ⟨m,path⟩ := RunGuardCold.Cost.bindVariable head
    (S := AnswerReady w e sig b j i ip) (by
      rintro l h ⟨seen,_,active,k,a,pre,ent,wide,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
      obtain ⟨cov,act,_⟩ := seen.traced rfl p.covered
      rw [nr] at hd
      have hist := wide.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
        fun _ _ _ _ _ hit => NetRun.DenialVisit.Leaf.original hit
      have ticks : Span e sig (RunGuardCold.Fresh.Tick w e sig b) (j+1) (traceWith e sig b (j+1)) l h :=
        (pre.map (Q := RunGuardCold.Fresh.Tick w e sig b) fun _ _ _ _ _ s => Or.inl s).trans
          (hist.map fun _ _ _ _ _ s => Or.inr (Or.inl s))
      have hm : restricted w h.cpu.external :=
        ticks.fold (fun _ z => restricted w z.cpu.external) p.restricted fun _ _ _ _ prev _ hit =>
          prev.frame ((hit.park hw).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
      have fj := RunGuardCold.Fresh.VisitWrite.dispatchFilter ent fresh hd mt
      obtain ⟨count,_,run⟩ := body pre ent hist fresh hd mt (allowedEntry src ent fresh hd mt cap)
        rd kc hm
      have guarded := CopyGuard.onTrace run act cov active priv
      refine ⟨count,(guarded.map (Q := WithBoundary e sig b (VisitTick B w e sig))
        fun _ _ _ _ _ s => ⟨.inr s.1,s.2⟩).weaken ?_⟩
      rintro t d ⟨out,nb,fr⟩
      refine ⟨?_,nb,fj.trans fr⟩
      rcases out with en | ⟨en,ch,fx⟩ | en
      · exact .inl (finishAt src call pre ent hist rd kp dk fresh hd mt en)
      · exact .inr (.inl (finishAtW src call pre ent hist rd kp dk fresh hd mt en ch fx))
      · exact .inr (.inr (finishAtCwd src call pre ent hist rd kp dk fresh hd mt en)))
  refine ⟨c0+CopyGuard.Dispatch.freshCost rr.toNat+m+14,by omega,path.history.bind ?_⟩
  rintro l c ⟨span,long,rp,nb,fc⟩
  obtain ⟨cov,act,_⟩ := span.traced rfl p.covered
  rcases rp with rp | rp | rp
  · have ans := Kernel.Proofs.CopyFsReply.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitMkdir.answerLeafF
      call.env p src chk call rp long nb
    apply ((CopyGuard.offTrace ans act cov (fun t => t.2)).map
      (Q := WithBoundary e sig b (VisitTick B w e sig))
      fun _ _ _ _ _ s => ⟨.inl (.inr (NetRun.DenialVisit.RowLeaf.fixed (P := HistKeptF) s.1.1)),s.2⟩).weaken
    rintro _ d ⟨pick,res,keep,privD,fr⟩
    exact .inl ⟨⟨_,pick.ready (by omega) res⟩,privD,keep.mono (fun _ hp => hp.1),
      (ProcessRun.field_load d i (off := 688) (by decide)).trans
        (congrArg UInt32.toBitVec pick.post.runnable),fc.trans fr⟩
  · have ans := Kernel.Proofs.CopyFsReply.Kernel.Proofs.Direct.RunGuardCold.Fresh.DescriptorPhysical.answerPhysF
      call.env p src chk call rp long nb
    apply ((CopyGuard.offTrace ans act cov (fun t => t.2)).map
      (Q := WithBoundary e sig b (VisitTick B w e sig))
      fun _ _ _ _ _ s => ⟨.inl (.inr (NetRun.DenialVisit.RowLeaf.fixed (P := HistKeptF) s.1.1)),s.2⟩).weaken
    rintro _ d ⟨⟨pick,res⟩,rd,keep,run,fr⟩
    exact .inl ⟨⟨_,pick.ready (by omega) res⟩,rd.core.priv,keep,
      (ProcessRun.field_load d i (off := 688) (by decide)).trans (congrArg UInt32.toBitVec run),
      fc.trans fr⟩
  · have ans := Kernel.Proofs.CopyFsReply.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitChdir.answerLeafFCwd
      call.env p src chk call rp long nb
    apply ((CopyGuard.offTrace ans act cov (fun t => t.2)).map
      (Q := WithBoundary e sig b (VisitTick B w e sig))
      fun _ _ _ _ _ s => ⟨.inl (.inr (NetRun.DenialVisit.RowLeaf.fixed (P := HistKeptF) s.1.1)),s.2⟩).weaken
    rintro _ d ⟨pick,res,keep,privD,fr⟩
    exact .inr ⟨⟨⟨_,pick.ready (by omega) res⟩,privD,keep⟩,
      (ProcessRun.field_load d i (off := 688) (by decide)).trans
        (congrArg UInt32.toBitVec pick.post.runnable),fc.trans fr⟩

end Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitMkdir
