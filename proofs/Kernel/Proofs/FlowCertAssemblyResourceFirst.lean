import Kernel.Proofs.FlowCertAssemblyResources
import Kernel.Proofs.FlowCertAssemblyPeerStart
import Kernel.Proofs.AssemblySliceLayoutFirst
import Kernel.Proofs.RoleLoaderCwd
import Kernel.Proofs.RoleLoaderWriteLayout
import Kernel.Proofs.NicAdminMacFirstBacking

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold (FirstStop adminPath)
open ProcessRun (field lm)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k : Nat}

theorem UserResources.first (first : Chosen FirstStop w e sig b k x) (hb : Booted pin w e b) :
    UserResources w x := by
  obtain ⟨_,_,_,out,_⟩ := first.2.landing
  obtain rfl := out.state
  have launch := out.launch.first
  obtain ⟨⟨_,_,_,done⟩,_⟩ := installedAtFirst hb (adminPath hb sig) launch
  obtain ⟨_,_,_,_,_,_,input,_,_,_,_,ret,_,_,_,issued,_,rt⟩ := done
  obtain ⟨dma,pool,slots⟩ := BootLayout.firstWriteBackingEarly hb launch
  obtain ⟨data,root⟩ := BootLayout.firstWords hb launch
  have small (v : Fin 16) (live : Transport.live lm (traceWith e sig b k) v) : v.val < 3 := by
    apply Classical.byContradiction
    intro large
    have state := first.2.first.topology.2.2.1 v
    rw [ite_eq_right large] at state
    change field (traceWith e sig b k) v lm.procStateOff = 0 at state
    change field (traceWith e sig b k) v lm.procStateOff = 1 ∨
      field (traceWith e sig b k) v lm.procStateOff = 2 at live
    rw [state] at live
    exact absurd live (by decide)
  refine ⟨rt,⟨BootLayout.firstPoolWord hb launch,data,pool,slots⟩,root,dma,
    fun v live => RoleLoader.firstCwd hb launch v (small v live),?_⟩
  intro v live
  have lt := small v live
  obtain ⟨_,_,_,_,_,_,startup,trace⟩ := issued.via
  have init := input.initial.stable hb.1 ret.frame
  have role : ∃ r : RoleLoader.Role, r.slot = v := by
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl
    · exact ⟨.service,rfl⟩
    · exact ⟨.tools,rfl⟩
    · exact ⟨.core,rfl⟩
  obtain ⟨r,eq⟩ := role
  have bounds := init.brk r
  rw [eq] at bounds
  refine bounds.frame ((startup.frame.mono ?_).trans (trace.frame.mono ?_))
  · intro p hp
    unfold UserAlloc.brkArea Direct.Window at hp
    refine ⟨SlotModel.Workspace.input (.inl (by omega)),?_,?_,?_⟩
    all_goals intro hit; unfold Direct.Window at hit; omega
  · intro p hp
    unfold UserAlloc.brkArea Direct.Window at hp
    refine ⟨SlotModel.Workspace.input (.inl (by omega)),?_⟩
    change (¬ Direct.Window 0x123ff50 176 p) ∧ ¬ Direct.Window 0x20d4dc 4 p
    unfold Direct.Window
    omega

end Kernel.Proofs.Direct.Assembly.Slice
