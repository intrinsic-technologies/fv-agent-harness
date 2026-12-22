import Kernel.Proofs.UserInstrFull

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

structure Retained (s t : BusCpu) : Prop where
  mxcsrMask : t.FXSAVE_MXCSR_Mask = s.FXSAVE_MXCSR_Mask
  active : t.Thread_Status = .THREAD_ACTIVE
  aet : t.AET_EVENT_CTRL.ENABLE = s.AET_EVENT_CTRL.ENABLE
  event : t.Current_Event = s.Current_Event
  segments : Segments t
  debug : RetainDebug s t

structure StepContinued (s t : BusCpu) : Prop extends Continued s t where
  resume : t.CPL = 3 → ResumeOK s t

def PathExit (i : Fin 16) (s : BusCpu) (r : Result Unit) (t : BusCpu) : Prop :=
  StrongExit i s r t ∧ (r = .ok () → StepContinued s t) ∧ (Returns r → Retained s t)

def PathReplay [Bindings] (i : Fin 16) (s : BusCpu) : Prop :=
  ∃ r t, Fetch_And_Execute.run s = some (r,t) ∧ PathExit i s r t ∧
  ∀ st m es, AgreeOn (ReadSet i) m s.external.ram → StackSupport s.external.ram m →
    ∃ u, Fetch_And_Execute.run (perturb s st m es) = some (r,u) ∧
      ReplayWith es t u s.external.ram m ∧ PathExit i (perturb s st m es) r u

variable {s t : BusCpu} {i : Fin 16} {r : Result Unit}

theorem Continued.retained (h : Continued s t) : Retained s t :=
  ⟨h.mxcsrMask,h.active,h.aet,h.event,h.segments,h.debug⟩

theorem FullExit.path (h : FullExit i s r t) : PathExit i s r t :=
  ⟨h.1,fun eq => ⟨h.2.1 (by rw [eq]; exact True.intro),h.2.2 eq⟩,
    fun hr => (h.2.1 hr).retained⟩

variable [Bindings]

theorem FullReplay.path (h : FullReplay i s) : PathReplay i s := by
  obtain ⟨r,t,run,post,rep⟩ := h
  refine ⟨r,t,run,post.path,?_⟩
  intro st m es v stack
  obtain ⟨u,hu,pair,post'⟩ := rep st m es v stack
  exact ⟨u,hu,pair,post'.path⟩

theorem PathReplay.strong (h : PathReplay i s) : StrongReplay i s := by
  obtain ⟨r,t,run,post,rep⟩ := h
  refine ⟨r,t,run,post.1,?_⟩
  intro st m es v stack
  obtain ⟨u,hu,pair,post'⟩ := rep st m es v stack
  exact ⟨u,hu,pair,post'.1⟩

end Kernel.Proofs.Direct.UserInstr
