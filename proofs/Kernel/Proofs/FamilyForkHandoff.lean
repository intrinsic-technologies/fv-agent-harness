import Kernel.Proofs.FamilyForkChosen

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b f : PlatformState}
  {s : TraceStates} {k l : Nat} {i : Fin 16} {ip : Addr}

theorem forker_ne_zero (r : Roles s k) (live : Transport.live lm (s k) i)
    (cap : field (s k) i lm.procCanForkOff ≠ 0) : i ≠ 0 := by
  rintro rfl
  exact cap (r.restricted live (by decide) (by decide)).2

variable [Kernel.Proofs.NetworkConfig]

theorem CopyHandoff.caller_ne_zero (h : CopyHandoff w e sig b k i ip l f) : i ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,ent,_,_,_,_,fr,c,_,_,_,_,_,_,_,_,_,copy,_,_⟩ := h
  have roles : Frame RoleBytes (traceWith e sig b k).cpu.external f.cpu.external :=
    fr.mono fun q hq => ⟨.inl (role_workspace hq),SysTransition.GuardBytes.outside (.inr hq) i,
      SysTransition.scratch_roles q hq⟩
  have word : memLoad (traceWith e sig b k).cpu.external (fieldAddr i 712) 32 = 1 :=
    (roles.load (n := 32) (role_inside i (off := 712) (by decide) (by decide))).symm.trans
      copy.pre.fork
  refine forker_ne_zero ent.origin.roles (.inl ent.origin.runnable) fun z => ?_
  have := (field_load (traceWith e sig b k) i (off := 712) (by decide)).symm.trans word
  have z' : Transport.procField lm (traceWith e sig b k) i 712 = 0 := z
  rw [z'] at this
  exact absurd this (by decide)

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
