import Kernel.Proofs.NicBarNetPlanRule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

nicbar_net_plan Schedule.start_zero_logged
nicbar_net_plan Schedule.start_args_logged
nicbar_net_plan Schedule.start_fs_args_logged
nicbar_net_plan Schedule.start_gs_args_logged
nicbar_net_plan Schedule.start_selectors_logged
nicbar_net_plan Schedule.start_bases_logged
nicbar_net_plan Schedule.start_segments_logged

nicbar_net_plan SlotModel.Schedule.owner_root_call_logged
nicbar_net_plan SlotModel.Schedule.start_root_call_detail_logged
nicbar_net_plan SlotModel.Schedule.start_segment_call_logged
nicbar_net_plan SlotModel.Schedule.start_publish_logged

nicbar_net_plan SlotModel.Schedule.start_owner_logged
nicbar_net_plan SlotModel.Schedule.finish_load_logged
nicbar_net_plan SlotModel.Schedule.install_slot_logged

nicbar_net_plan SlotModel.Schedule.next_plan_logged
nicbar_net_plan SlotModel.Schedule.to_save_logged
nicbar_net_plan SlotModel.Schedule.from_save_logged
nicbar_net_plan SlotModel.Schedule.to_load_logged
nicbar_net_plan SlotModel.Schedule.change_plan_logged

nicbar_net_plan SlotModel.Schedule.fresh_plan_logged
nicbar_net_plan SlotModel.Schedule.Changed.freshLogged

end Kernel.Proofs.Direct

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c : PlatformState} {i : Fin 16} {v ip sp pc : Addr} {x y : View} {gs : Bool} {pid : BitVec 32}

theorem switch_visit_audited (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (atSched : SysTransition.AtSchedule (view b))
    (cur : current b.cpu.external = (slotNum i).setWidth 32)
    (owned : owner b.cpu.external = (slotNum i).setWidth 32)
    (run : memLoad b.cpu.external (fieldAddr (successor i) 688) 32 = 1)
    (ctx : RoleLoader.Context b.cpu.external (successor i) ip sp)
    (ipLow : ip.toNat < 2^47) (spLow : sp.toNat < 2^47) :
    Resume.PlanCost e sig (NetRun.Audit e sig (VisitStep w e sig i)) 240 k b (LoggedVisit w e sig i ip sp k b) := by
  have first := change_plan_audited (sig := sig) (k := k) (v := 0) env sel atSched cur owned run
    (FxState.valid_loaded (i := successor i) ctx.fx) ctx.root ctx.fs (by decide)
  refine (NetRun.Audit.lift (Q := VisitStep w e sig i) first.history (fun s => .inl s)).bind
    (m := 157) ?_
  rintro j a ⟨path,lo,changed⟩
  have last := changed.freshAudited (k := j) (sig := sig) env ctx ipLow spLow
  apply (NetRun.Audit.lift (Q := VisitStep w e sig i) last.history (fun s => .inr s)).weaken
  rintro l c ⟨tail,hi,out⟩
  exact ⟨j,a,lo,hi,NetRun.Audit.log path,changed,NetRun.Audit.log tail,out⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
