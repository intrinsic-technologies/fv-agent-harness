import Kernel.Proofs.ProcessSwitchImageNetCut
import Kernel.Proofs.ProcessSwitchNet

namespace Kernel.Proofs.Direct.ProcessSwitch.ImageNet
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall CodeCheck)
open SlotModel.SysTransition.Driver.Framed (Prefix)
open RunGuardCold.Fresh (FreshKeep)
open PipeRetry (Bound)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i v : Fin 16} {j k d n : Nat} {ip p : Addr} {o : StepObs}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem disjoint (ne : v ≠ i) (hv : (c6iMetalLayout.slotRange v).contains p)
    (hi : (c6iMetalLayout.slotRange i).contains p) : False := by
  have sep := c6iMetalLayout_valid.slotsPairwiseDisjoint v i ne
  unfold PhysRange.disjoint at sep
  unfold PhysRange.contains at hi hv
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem kernelSlot (hw : valid w) (step : SlotModel.KernelChecked w e sig k a c o)
    (v : Fin 16) : Frame (c6iMetalLayout.slotRange v).contains a.cpu.external c.cpu.external :=
  SlotModel.ExitStep.slot (i := v) (f := 0) (.inl step) hw v

theorem secureSlot (hw : valid w) (step : SlotModel.HighCert.KernelSecure D J w e sig k a c o)
    (v : Fin 16) (avoid : ∀ p, (c6iMetalLayout.slotRange v).contains p → ∀ x, ¬ J p x) :
    Frame (c6iMetalLayout.slotRange v).contains a.cpu.external c.cpu.external := by
  have tr := step.kernel
  have off : SlotModel.SysTransition.StoresAvoid (c6iMetalLayout.slotRange v).contains e sig k a := by
    intro p x mem hp
    have safe := SlotModel.NanoTime.slot_outside hw v p hp
    exact avoid p hp x (tr.trace.journal mem safe.2 safe.1.1)
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame tr.replays off
  exact fr.trans (device_frame_on tr.edge ret tr.trace.dma (SlotModel.SysTransition.trace_bar tr.trace)
    fun _ hp hit => RunSecurity.nic_outside_slot hw hit v hp)

theorem prefixSlot (hw : valid w) (pre : Prefix w e sig k a c o) (v : Fin 16) :
    Frame (c6iMetalLayout.slotRange v).contains a.cpu.external c.cpu.external := by
  rcases pre with first | step
  · have pid : SlotModel.SysTransition.PidStep w e sig k a c o := .inl first.1.1
    rcases pid.dispatch with debug | kernel
    · exact SlotModel.ProcessRun.debug_slots debug v
    exact kernelSlot hw kernel v
  exact kernelSlot hw step.1.1.1.request.kernel v

theorem prefixTick (hw : valid w) (edge : Edge e sig k a c o) (pre : Prefix w e sig k a c o) :
    Tick i k a c o := by
  have ans := SlotModel.NetRow.rxPrefixAnswer hw edge pre
  exact ⟨(Prefix.passive (b := a) hw pre).1.priv,ans.files.2.2,ans.tables,
    fun v _ => prefixSlot hw pre v⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem fileOff (hw : valid w) (p : Addr) (hp : Registry.fileBytes p) : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  intro hit
  have := RunSecurity.nic_bound hw hit
  have := Registry.file_bounds hp
  omega

theorem clockTick (hw : valid w) (edge : Edge e sig k a c o)
    (hit : SlotModel.ClockRow.CallTick i w e sig b k a c o) : Tick i k a c o := by
  rcases hit with pre | ⟨ct,_⟩
  · exact prefixTick hw edge pre
  have step := NetRun.DenialVisit.ClockCall.Tick.secure ct.1.plain
  refine ⟨step.kernel.priv.1,?_,step.kernel.descriptors,?_⟩
  · exact NetRun.DenialVisit.ClockCall.Tick.frame ct.1.plain
      (fun _ hp => .inl (.inl (.inr hp))) (fileOff hw)
  intro v ne
  exact secureSlot hw step v fun _ hp _ wr => disjoint ne hp wr.2

theorem randomTick (hw : valid w) (edge : Edge e sig k a c o)
    (hit : SlotModel.RandomRow.CallTick i w e sig b k a c o) : Tick i k a c o := by
  rcases hit with pre | ⟨⟨rt,_⟩,_⟩
  · exact prefixTick hw edge pre
  have chk := CodeCheck.dropRx (CodeCheck.dropSlot rt.1)
  have step := (CodeCheck.control chk).1
  have kept {K : Addr → Prop} (off : SlotModel.SysTransition.StoresAvoid K e sig k a)
      (sep : ∀ p, K p → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) : Frame K a.cpu.external c.cpu.external := by
    obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays off
    exact fr.trans (device_frame_on step.edge ret step.dma (SlotModel.SysTransition.trap_bar step) sep)
  refine ⟨step.priv.1,kept ?_ (fileOff hw),step.descriptors,?_⟩
  · exact fun p x mem hp => chk.1.2.1.1 p x mem (.inl (.inl (.inr hp)))
  intro v ne
  refine kept ?_ fun _ hp hit => RunSecurity.nic_outside_slot hw hit v hp
  intro p x mem hp
  have safe := SlotModel.NanoTime.slot_outside hw v p hp
  exact disjoint ne hp (step.journal mem safe.2 safe.1.1)

theorem clockCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 32)
    (lt : j < d) (bound : Bound e sig b d) : Cut w e sig b j i d := by
  obtain ⟨_,_,plan⟩ := SlotModel.ClockRow.clockTyped (handlerEntry entry) call nr
  refine ofPlan entry lt bound plan (clockTick entry.here.boot.1) ?_
  rintro _ _ ⟨r,_,pos,pk,res,keep,_⟩
  exact ⟨⟨r,pk.ready pos res⟩,fun _ ne => FreshKeep.held keep ne,FreshKeep.fx keep⟩

theorem randomCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 33)
    (lt : j < d) (bound : Bound e sig b d) : Cut w e sig b j i d := by
  obtain ⟨_,_,plan⟩ := SlotModel.RandomRow.randomTypedLocal (handlerEntry entry) call nr
  refine ofPlan entry lt bound plan (randomTick entry.here.boot.1) ?_
  rintro _ _ ⟨r,_,pos,pk,res,keep,_⟩
  exact ⟨⟨r,pk.ready pos res⟩,fun _ ne => FreshKeep.held keep ne,FreshKeep.fx keep⟩

end Kernel.Proofs.Direct.ProcessSwitch.ImageNet
