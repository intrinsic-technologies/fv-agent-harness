import Kernel.Proofs.ScheduleRunChangeLoad
import Kernel.Proofs.ScheduleRunStartupRegistry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem ChangeDetail.outside {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {i : Fin 16} {k : Nat} {b c : PlatformState} {o : StepObs}
    (step : ChangeDetail w e sig i k b c o) (env : EnvValid c6iMetalLayout e) :
    Frame (SlotModel.NanoTime.outside w) b.cpu.external c.cpu.external := by
  rcases step with (h | ⟨ready,clear,pc,src,save⟩) | h
  · exact (StartCheck.kernel h).outside
  · have fr := (fx_save_kept env ready clear pc src save).2.2
    refine fr.mono fun p hp => ⟨hp.1,fun hit => hp.2 (.inl ?_)⟩
    have := FxState.Save.region_bounds i hit
    omega
  · exact h.toStartCheck.outside

end Kernel.Proofs.Direct.Schedule

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l : Nat}
  {a b c : PlatformState} {i : Fin 16} {ip sp v : Addr} {m n : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem ChangeBytes.outer (i : Fin 16) : Inside (ChangeBytes i) 0x123ff48 8 := by
  have rd := savedStack (a := 0x123ff48) i (by decide) (by decide)
  refine ⟨rd.1,rd.2.1,fun p lo hi =>
    ⟨(rd.2.2 p lo hi).1,?_,?_,?_,(rd.2.2 p lo hi).2⟩⟩
  all_goals
    simp only [BitVec.reduceToNat] at lo hi
    unfold Window
    omega

theorem change_memory (sel : Selected w e i b) (ready : Ready w e c)
    (fr : Frame (ChangeBytes i) b.cpu.external c.cpu.external)
    (outside : Frame (NanoTime.outside w) b.cpu.external c.cpu.external) :
    Registry.BootMemory c.cpu.external := by
  have initial : Registry.BootMemory b.cpu.external :=
    ⟨⟨sel.image,sel.memory.holes,sel.memory.slots⟩,
      sel.memory.installed,fun p hp => sel.memory.trap p (.inr hp)⟩
  have tables : Frame BootPT.area b.cpu.external c.cpu.external :=
    fr.mono fun _ hp => ChangeBytes.held i (j := i) (.inl hp)
  exact initial.frame (Registry.switch_boot_bytes ready.world tables outside)

structure Changed (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (v : Addr)
    (b c : PlatformState) : Prop where
  selected : Selected w e (successor i) c
  atRestore : AtRestore (successor i) c.cpu.external (view c)
  outer : memLoad c.cpu.external 0x123ff48 64 = 0x2070b2
  frame : Frame (ChangeBytes i) b.cpu.external c.cpu.external
  preserved : ∀ u, Preserved u b.cpu.external c.cpu.external
  ordinary : UserAccess.OrdinaryData c.cpu
  fs : Get_Segment_Base c.cpu.FS = .ok v
  gs : Get_Segment_Base c.cpu.GS = .ok 0

theorem Changed.context (h : Changed w e i v b c)
    (ctx : RoleLoader.Context b.cpu.external (successor i) ip sp) :
    RoleLoader.Context c.cpu.external (successor i) ip sp :=
  ctx.frame (h.frame.mono fun _ hp => ChangeBytes.context (successor_ne i) hp)

theorem Changed.parked {pid : BitVec 32} {result : Addr} (h : Changed w e i v b c)
    (pending : Parked i pid result b.cpu.external) : Parked i pid result c.cpu.external :=
  pending.held (h.preserved i).held

theorem change_finish (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (atSched : SysTransition.AtSchedule (view b))
    (path : Span e sig (ChangeDetail w e sig i) k b l c)
    (sa : Selected w e i a) (start : Frame (BeforeLoad i) b.cpu.external a.cpu.external)
    (res : Loaded w e (successor i) v a c) : Changed w e i v b c := by
  have fr : Frame (ChangeBytes i) b.cpu.external c.cpu.external :=
    (start.mono fun _ hp => BeforeLoad.change hp).trans (res.frame.mono fun _ hp => hp.install)
  have outside : Frame (NanoTime.outside w) b.cpu.external c.cpu.external :=
    path.fold (fun _ t => Frame (NanoTime.outside w) b.cpu.external t.cpu.external)
      (.refl _) fun _ _ _ _ prev _ step => prev.trans (step.outside env)
  have final := change_memory sel res.ready fr outside
  have post : Selected w e (successor i) c :=
    ⟨res.ready,res.kernel,res.system sa.system,final.image,res.root,
      final.slot res.ready.toBoundary,by rw [res.debugctl]; exact sa.off⟩
  exact ⟨post,res.atRestore,(fr.load (n := 64) (ChangeBytes.outer i)).trans atSched.ret,fr,
    fun u => ⟨fr.mono fun _ hp => ChangeBytes.held i hp,
      outside.mono (NanoTime.slot_outside sel.ready.world u)⟩,res.ordinary,res.fs,res.gs⟩

theorem change_plan (env : EnvValid c6iMetalLayout e)
    (sel : Selected w e i b) (atSched : SysTransition.AtSchedule (view b))
    (cur : current b.cpu.external = (slotNum i).setWidth 32)
    (owned : owner b.cpu.external = (slotNum i).setWidth 32)
    (run : memLoad b.cpu.external (fieldAddr (successor i) 688) 32 = 1)
    (fx : FxState.ValidSlot b.cpu.external (successor i))
    (root : memLoad b.cpu.external (fieldAddr (successor i) 728) 64 =
      c6iMetalLayout.slotPml4 (successor i))
    (fs : memLoad b.cpu.external (fieldAddr (successor i) 736) 64 = v) (low : v.toNat < 2^47) :
    Resume.PlanCost e sig (ChangeDetail w e sig i) 83 k b (fun _ c => Changed w e i v b c) := by
  let post := fun (_ : Nat) (c : PlatformState) =>
    ∃ a, Selected w e i a ∧ Frame (BeforeLoad i) b.cpu.external a.cpu.external ∧
      Loaded w e (successor i) v a c
  have plan : Resume.PlanCost e sig (ChangeDetail w e sig i) 83 k b post := by
    have first := to_load (sig := sig) (k := k) env sel atSched cur owned run
    refine (first.map (Q := ChangeDetail w e sig i) (fun _ _ _ _ _ step => .inl step)).bind
      (m := 27) ?_
    rintro j a ⟨sa,loc,fr⟩
    have dest := load_target sa fr cur fx root fs low
    have last := install_slot (sig := sig) (k := j) env sa.ready sa.kernel loc dest
    apply (last.map (Q := ChangeDetail w e sig i) (fun _ _ _ _ _ step => .inr step.1)).weaken
    intro _ _ h
    exact ⟨a,sa,fr,h⟩
  apply plan.history.weaken
  rintro _ _ ⟨path,_,a,sa,fr,res⟩
  exact change_finish env sel atSched path sa fr res

end Kernel.Proofs.Direct.SlotModel.Schedule
