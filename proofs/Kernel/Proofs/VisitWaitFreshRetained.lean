import Kernel.Proofs.VisitWaitFreshMemory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Assembly.Slice (AnswerStop)
open SlotModel.SysTransition (IssuedCall OutsideCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {j n k l t : Nat} {i : Fin 16} {ip : Addr} {x y : View} {C : Prop}

def RetainedReply (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) : Resume.Post := fun t c =>
  (Blocked.Ready w e sig b i j t c ∧ Transfer (traceWith e sig b) j t ∧
    WaitMemory (traceWith e sig b j) c) ∨
  (Assembly.Device w e sig b t c ∧ RunService.Registration e sig b t c ∧
    ReplyCost e sig w b 14 t c (fun u d =>
      AnswerStop w e sig b j i u d ∧ Transfer (traceWith e sig b) j u ∧
        WaitMemory (traceWith e sig b j) d))

theorem retainReply (ent : SlotModel.SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y 24 0x200cae x) (mt : Matches x (view h))
    (path : Span e sig (BodyTick w e sig b C i) l h t c)
    (res : SlotModel.HighCert.TrapResult (fun _ => False) w e h (Result w i h) c)
    (reply : AtReply w e sig b j i t c) : RetainedReply w e sig b j i t c := by
  have before : Frame (fun p => Inputs p ∧ OutsideCall i p)
      (traceWith e sig b j).cpu.external h.cpu.external :=
    (ent.frame.mono fun _ hp => hp.1).trans (toEntry fresh hd mt)
  rcases reply with ⟨_,⟨p,tr⟩ | ⟨dev,reg,v,eq,he,rep,top,ready,value,rd,kc,out⟩⟩
  · exact .inl ⟨p,tr,waitMemory ent.selected.ready.world before path res (.refl _) p.runnable⟩
  have stride : (view c).regs[15] = SlotModel.Schedule.stride i := by
    obtain ⟨_,_,_,_,_,_,_,⟨_,done,sh⟩,rel,_⟩ := res
    obtain ⟨_,_,ret⟩ := SlotModel.SysTransition.WaitDone.returned done
    rw [rel.regs,sh.regs,ret.r15]
    show (view h).regs[15] = _
    rw [mt.regs,hd.keep 15 (by decide) (by decide)]
    exact fresh.stride
  refine .inr ⟨dev,reg,v,eq,he,rep,top,ready,value,rd,kc,?_⟩
  intro u d endReply
  obtain ⟨⟨r,ans⟩,tr⟩ := out endReply
  exact ⟨⟨r,ans⟩,tr,waitMemory ent.selected.ready.world before path res
    (replyOutside rep stride endReply) ans.runnable⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
