import Kernel.Proofs.VisitWaitFreshRoute
import Kernel.Proofs.VisitWaitFreshBody
import Kernel.Proofs.VisitWaitFreshAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit
open Assembly.Slice (AnswerStop)
open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep CodeCheck ParkRich)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {j n k l t : Nat} {i : Fin 16} {ip : Addr} {x y : View} {C : Prop}

def AtReply (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) : Resume.Post := fun t c =>
  AtCut VisitInvariant w e sig b j t c ∧
  ((Blocked.Ready w e sig b i j t c ∧ Transfer (traceWith e sig b) j t) ∨
    (Assembly.Device w e sig b t c ∧ RunService.Registration e sig b t c ∧
      ReplyCost e sig w b 14 t c (fun u d =>
        AnswerStop w e sig b j i u d ∧ Transfer (traceWith e sig b) j u)))

theorem atReply (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 24)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h)
    (kp : SlotModel.Kept a h) (dk : SlotModel.DataKept a h)
    (fresh : SlotModel.SysTransition.Fresh i (view a) y)
    (hd : SlotModel.SysTransition.Handler y 24 0x200cae x) (mt : Matches x (view h))
    (p : AtHandler w e sig b l i h) (cut : AtCut VisitInvariant w e sig b j l h)
    (stop : AtCut VisitInvariant w e sig b j t c)
    (path : Span e sig (BodyTick w e sig b C i) l h t c)
    (long : j+1+1 ≤ t) (post : BodyPost w e i h t c) :
    AtReply w e sig b j i t c := by
  have src := entry.src
  have chk := (entry.log.user src.user.cpu.ready.slot.user.cpl).1
  have body : Span e sig (Tick w e sig b) l h t c :=
    path.map fun _ _ _ _ _ hit => .inr (.inr hit.checked.2)
  have secure := path.map (Q := SlotModel.HighCert.TrapSecure (fun _ => False)
    (SlotModel.UserCopy.Bulk.slotStores true i) w e sig) fun _ _ _ _ _ hit =>
      (CodeCheck.control hit.raw).1
  have mx := ParkRich.mxcsr (path.map fun _ _ _ _ _ hit => hit.paired.1)
  obtain ⟨⟨_,res⟩,kc2⟩ := post
  refine ⟨stop,?_⟩
  by_cases bl : (view c).regs[0] = KernelObjects.Dispatch.kBlock
  · obtain ⟨r1,r2,r3,r4,r5,r6,yv,⟨z,done,shz⟩,rel,st⟩ := res
    have bd := waitBlockedDone p.world p.word done shz rel.regs bl
    have res' : SlotModel.HighCert.TrapResult (fun _ => False) w e h
        (fun y => BodyDone w (view h) y) c := ⟨r1,r2,r3,r4,r5,r6,yv,bd,rel,st⟩
    have rp := finishOf src call pre ent hist rd kc kp dk fresh hd mt body secure mx res'
      (fun _ q => q) kc2
    exact .inl ⟨rp.blocked entry.here src chk call (cost := 1) (by decide) long
      (by rw [nr]; unfold Assembly.Slice.RetryNumber; decide) bl,blockTransfer src nr rp stop.actual⟩
  have dr : Frame RunService.DriverWord h.cpu.external c.cpu.external := by
    obtain ⟨_,_,_,_,_,_,_,⟨_,done,sh⟩,_,stable⟩ := res
    exact (SlotModel.SysTransition.waitActual p.world (.inl rfl) done sh stable).mono
      fun _ hp => SlotModel.SysTransition.kept_driver (.inl rfl) hp
  obtain ⟨dev,reg⟩ := p.dev.guarded cut.boot cut.covered
    (path.map fun _ _ _ _ _ hit => hit.paired.1.tick.2.2.2.2.1) dr p.reg
  obtain ⟨v,eq,he,rep,top,ready,value,rdC,kcC,out⟩ := VisitWait.waitAnswer call.env entry.here
    src chk call pre ent hist rd kc kp dk fresh hd mt body secure mx res kc2 bl
  refine .inr ⟨dev,reg,v,eq,he,rep,top,ready,value,rdC,kcC,?_⟩
  intro u d reply
  obtain ⟨r,ans⟩ := out reply
  have act := (reply.1.traced stop.actual stop.covered).2.1
  obtain ⟨_,_,_,_,_,_,_,_,tram,md⟩ := reply
  exact ⟨⟨r,ans⟩,answerTransfer src nr ent fresh hd mt res (replyFrame rep tram md)
    act ans.selected.ready.core.priv⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWait
