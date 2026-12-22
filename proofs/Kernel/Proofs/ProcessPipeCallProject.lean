import Kernel.Proofs.ProcessPipeCallInterface
import Kernel.Proofs.ProcessPipeCallWriteReceiptPlan
import Kernel.Proofs.ProcessPipeCallReadReceiptPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.PageTable
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c z : PlatformState} {i : Slot} {p : Fin 16} {ret sp va : Addr}
  {t n u : Nat} {o : StepObs} {m : Ram} {K : Addr → Prop} {x : View}

abbrev HandlerCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Slot) (wr : Bool) : Check :=
  CodeCheck (fun _ => False) (handlerStores w i wr) w e sig
    (WithRx (TameKcR (i ≠ 0) (NonRow PhysKeep) e sig))

private theorem readLog
    (h : HighCert.TrapSecure (fun _ => False) (target m i va n) w e sig t a c o) :
    HighCert.TrapSecure (fun _ => False) (handlerStores w i false) w e sig t a c o := by
  have widen : ∀ d v, target m i va n d v → handlerStores w i false d v := by
    rintro d v ⟨_,_,hit⟩
    exact ⟨rfl,userByteAddress_in_slot hit⟩
  cases h with
  | pause irq => exact .pause irq
  | issue witness live =>
    obtain ⟨bus,h,svc⟩ := witness.bus
    exact .issue ⟨witness.ready,witness.clear,witness.site.logMono widen,witness.ip,
      witness.same,witness.guard,bus,⟨h.uniform,h.allowed,
        fun _ _ mem off => widen _ _ (h.recorded _ _ mem off),h.raw⟩,svc⟩ live

private theorem readCheckOf (keep : ∀ d, NonRow PhysKeep d → K d)
    (h : ReadCheck (i ≠ 0) K (target m i va n) w e sig t a c o) :
    HandlerCheck w e sig i false t a c o := by
  obtain ⟨⟨⟨step,ctrl⟩,⟨⟨avoid,mx⟩,reads⟩,rx⟩,skip⟩ := h
  exact ⟨⟨⟨readLog step,ctrl⟩,⟨⟨fun _ _ hit hp => avoid _ _ hit (keep _ hp),mx⟩,reads⟩,rx⟩,skip⟩

theorem emptyCheck
    (h : EmptyReadCheck (i ≠ 0) w e sig z i p t a c o) :
    HandlerCheck w e sig i false t a c o :=
  readCheckOf (fun _ hp => ⟨hp.1,fun _ => hp.2⟩) h

theorem dataCheck
    (h : DataReadCheck (i ≠ 0) w e sig b u z i p sp ret t a c o) :
    HandlerCheck w e sig i false t a c o := by
  rcases h with pre | ⟨_,_,_,_,_,_,_,_,edge,_,_⟩
  · exact readCheckOf (fun _ hp => hp.1) pre
  exact readCheckOf (fun _ hp => hp) edge

theorem writeCheck
    (h : WriteVisit (i ≠ 0) w e sig x i sp ret t a c o) :
    HandlerCheck w e sig i true t a c o := by
  obtain ⟨⟨ctrl,phase,rx⟩,skip⟩ := h
  rcases phase with ⟨⟨avoid,mx⟩,reads⟩ | ⟨rest,_⟩
  · exact ⟨⟨ctrl,⟨⟨fun _ _ hit hp => avoid _ _ hit hp.1,mx⟩,reads⟩,rx⟩,skip⟩
  exact ⟨⟨ctrl,rest,rx⟩,skip⟩

theorem dataOutput (h : DataReadPost w e sig b a i p sp ret t c) :
    HighCert.TrapResult (fun _ => False) w e a (handlerPost w a i false sp ret) c ∧
      Direct.SysTransition.kernelCode c.cpu.CS := by
  obtain ⟨y,cur,post,_⟩ := h
  obtain ⟨ready,seg,kept,data,caches,back,same,frame,code⟩ := cur.atStore
  exact ⟨⟨ready,seg,kept,data,caches,back,y,post,same,frame⟩,code⟩

theorem emptyOutput (h : EmptyReadPost w e a i p sp ret t c) :
    HighCert.TrapResult (fun _ => False) w e a (handlerPost w a i false sp ret) c ∧
      Direct.SysTransition.kernelCode c.cpu.CS := by
  obtain ⟨⟨ready,seg,kept,data,caches,back,y,post,same,frame⟩,code⟩ := h
  exact ⟨⟨ready,seg,kept,data,caches,back,y,post.1,same,frame⟩,code⟩

theorem writeOutput (h : HighCert.TrapResult (fun _ => False) w e a
    (ReceiptPost (view a) i p sp ret) c) :
    HighCert.TrapResult (fun _ => False) w e a (handlerPost w a i true sp ret) c := by
  obtain ⟨ready,seg,kept,data,caches,back,y,post,same,frame⟩ := h
  exact ⟨ready,seg,kept,data,caches,back,y,.inl post.1,same,frame⟩

end Kernel.Proofs.Direct.ProcessPipeCall
