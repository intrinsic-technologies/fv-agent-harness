import Kernel.Proofs.SlotModelCallMemory
import Kernel.Proofs.SlotModelHandler

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.Schedule Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k h l cost t : Nat}
  {b a c : PlatformState} {i : Fin 16} {ip : Addr} {o : StepObs}

theorem RequestStep.slot (h : RequestStep w e sig k a c o) (hw : valid w) (u : Fin 16) :
    Frame (c6iMetalLayout.slotRange u).contains a.cpu.external c.cpu.external := by
  rcases h.kernel with pause | ⟨_,ret⟩
  · exact pause.stable.mono fun p hp => (NanoTime.slot_outside hw u p hp).1
  obtain ⟨_,issue,svc⟩ := ret.bus
  have cpu := issue.frame
  rw [(raised_fields (sig k) a).2.2.2.2.1] at cpu
  exact (cpu.mono fun p hp => (NanoTime.slot_outside hw u p hp).2).trans
    (svc.frame.mono fun p hp => (NanoTime.slot_outside hw u p hp).1.2)

structure DispatchPrefix (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr)
    (k : Nat) (a : PlatformState) (t : Nat) (c : PlatformState) : Prop where
  entry : AtDispatchEntry w e sig b j i ip k a
  path : Span e sig (RequestStep w e sig) k a t c
  covered : CoveredPrefix e sig b t
  state : traceWith e sig b t = c
  prior : UserRun.Prior sig t c
  descriptors : UserRun.TableFrame a c
  guards : Frame GuardBytes (traceWith e sig b j).cpu.external c.cpu.external
  root : c.cpu.CR3 = c6iMetalLayout.slotPml4 i
  tables : Frame BootPT.area a.cpu.external c.cpu.external
  slots : ∀ u, Frame (c6iMetalLayout.slotRange u).contains a.cpu.external c.cpu.external

theorem AtDispatchEntry.prefixOf (src : AtDispatchEntry w e sig b j i ip k a)
    (path : Span e sig (RequestStep w e sig) k a t c) :
    DispatchPrefix w e sig b j i ip k a t c := by
  obtain ⟨cov,state,_⟩ := path.traced src.state src.covered
  have kernel := RequestStep.path path
  refine ⟨src,path,cov,state,src.conditions.prior.block kernel,.block kernel,?_,?_,
    RequestStep.tables path,?_⟩
  · exact path.fold (fun _ z => Frame GuardBytes (traceWith e sig b j).cpu.external z.cpu.external)
      src.origin.guards fun _ _ _ _ prev _ edge => prev.trans edge.guards
  · exact path.fold (fun _ z => z.cpu.CR3 = c6iMetalLayout.slotPml4 i)
      src.selected.root fun _ _ _ _ prev _ edge => edge.kernel.root.trans prev
  · intro u
    exact path.fold (fun _ z => Frame (c6iMetalLayout.slotRange u).contains a.cpu.external z.cpu.external)
      (.refl _) fun _ _ _ _ prev _ edge => prev.trans (edge.slot src.selected.ready.world u)

namespace DispatchPrefix
variable (p : DispatchPrefix w e sig b j i ip k a t c)
include p

theorem current : ramReadU32 c.cpu.external lm.currentSlotAddr = i.val.toUInt32 :=
  (same_current p.guards).trans p.entry.origin.current

end DispatchPrefix

end Kernel.Proofs.Direct.SlotModel.SysTransition
