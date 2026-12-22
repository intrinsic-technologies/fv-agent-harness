import Kernel.Proofs.VisitWaitFreshRetained
import Kernel.Proofs.EgressRunPassive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open EgressRun (TxIndices)
open RunService (DriverWord GuardedCpu)
open SlotModel.SysTransition (IssuedCall OutsideCall waitActual)
open Schedule (procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j n : Nat} {ip : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem farTxIndices {q : Addr} {m : Ram} (hp : TxIndices q) : Far i m q := by
  unfold TxIndices Window at hp
  refine far_low (.inl (.inl (by omega))) ?_ (.inl (by omega)) fun v => by have := v.isLt; omega
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

def QueueReply (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) : Resume.Post := fun t c =>
  RetainedReply w e sig b j i t c ∧
    Span e sig (GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) t c ∧
    Frame DriverWord (traceWith e sig b (j+1)).cpu.external c.cpu.external ∧
    Frame TxIndices (traceWith e sig b (j+1)).cpu.external c.cpu.external

theorem toQueueReply (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 24) :
    PhysicalPlan VisitInvariant w e sig b (QueueReply w e sig b j i) (j+1)
      (traceWith e sig b (j+1)) := by
  have hw := entry.here.boot.1
  obtain ⟨cost,front⟩ := VisitRead.entryPlan entry call (cost := 185) fun o => VisitWait.routedWait4 o nr
  obtain ⟨m,plan⟩ := Cost.bindVariable front.history (S := QueueReply w e sig b j i) (by
    rintro l h ⟨span,lo,req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
    have hd24 : SlotModel.SysTransition.Handler y 24 0x200cae x := by
      rw [nr] at hd
      exact hd
    have initial := (pre.map (Q := GuardedCpu w e sig)
      fun _ _ _ _ _ s => s.guarded hw).trans
      (hist.map fun _ _ _ _ _ s => (Altered.Step.ofAvoid s kept_roles).guarded hw)
    have before : Frame (fun p => Inputs p ∧ OutsideCall i p)
        (traceWith e sig b (j+1)).cpu.external h.cpu.external := by
      have ah := toEntry fresh hd24 mt
      exact fun q hq => (ah q hq).trans ((ent.frame q hq.1).trans (call.call.frame q hq.1).symm)
    have p := handler entry call pre ent hist rd kc kp fresh hd24 mt
    have cut := entry.cut span
    obtain ⟨m,_,body⟩ := p.body entry cut ent kp hm req
    refine ⟨m,body.history.weaken ?_⟩
    rintro t c ⟨sp,_,⟨C,path⟩,long,post⟩
    have result := atReply entry call nr pre ent hist rd kc kp dk fresh hd24 mt p cut
      (entry.cut (span.trans sp)) path (by omega) post
    have reply := retainReply ent fresh hd24 mt path post.1.2 result
    have cpu := initial.trans (path.map fun _ _ _ _ _ hit => hit.paired.1.tick.2.2.2.2.1)
    obtain ⟨_,_,_,_,_,_,_,⟨_,done,sh⟩,_,stable⟩ := post.1.2
    have mid := waitActual hw (.inl rfl) done sh stable
    have fr : Frame (Far i h.cpu.external) (traceWith e sig b (j+1)).cpu.external c.cpu.external :=
      (before.mono fun _ hp => ⟨hp.1,hp.2.1⟩).trans (mid.mono fun _ hp => hp.2.2)
    exact ⟨reply,cpu,fr.mono fun _ hp => far_driver hp,fr.mono fun _ hp => farTxIndices hp⟩)
  exact ⟨cost+185+m,by omega,plan⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
