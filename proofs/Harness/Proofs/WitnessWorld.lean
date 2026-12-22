import Harness.Proofs.FamilyChoice
import Harness.Proofs.Controller.PackedEntry
import Harness.Proofs.Tools.ElfBytes
import Harness.Proofs.ServiceLaunchAtEntry
import Harness.Spec.Platform.BootDevice
import Harness.Proofs.SpecSupport.Platform.WitnessPlatform

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

noncomputable section

namespace JobChannel.HTTPS.Agent.Witness

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Elf
open Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PacketFilter Kernel.Spec.Statement Kernel.Spec.Execution Harness.Spec.Runtime

open Harness.Spec.Headline

/- Reuse the same boot construction for every task. If there were a task
without the required boots, the construction would apply to that task. -/
open scoped Classical in
noncomputable def bootTask : Controller.Edition :=
  if failure : ∃ ed, ¬ BootFor ed then Classical.choose failure else .primeCounting

theorem everyTask (boots : BootFor bootTask) : BootGuarantee := by
  intro ed
  apply Classical.byContradiction
  intro bad
  have ex : ∃ e, ¬ BootFor e := ⟨ed, bad⟩
  unfold bootTask at boots
  rw [dite_eq_left ex] at boots
  exact Classical.choose_spec ex boots

def mac : MacAddr := ⟨0x52,0x54,0,0x12,0x34,0x56⟩

def world (service : ByteArray) : InitialWorld where
  layout := c6iMetalLayout
  netCfg := effectiveFilter large.netCfg mac
  deviceMac := mac
  elfService := service
  elfController := Controller.Built.image bootTask
  elfTools := ToolsElf.image
  inodes := bootRamfsInodes c6iMetalLayout 1
  payload := fun i => if i = 3 then ⟨#[65]⟩ else ByteArray.empty

theorem world_valid {service : ByteArray} (ok : ValidUserElf service) :
    (world service).ValidFor large.layout large.netCfg := by
  refine ⟨?_,rfl,rfl,1,by decide,rfl⟩
  refine ⟨c6iMetalLayout_valid,rfl,by change ValidNicMmioBase 0xa8000000; decide,
    ok,ToolsElf.startup.1,(Controller.Built.startup bootTask).1,?_,?_,?_,?_,?_⟩
  · change ((bootRamfsInodes c6iMetalLayout 1).map (·.id)).Nodup
    decide
  · change ((bootRamfsInodes c6iMetalLayout 1).map (·.path)).Nodup
    decide
  · intro m hm
    change m ∈ bootRamfsInodes c6iMetalLayout 1 at hm
    simp only [bootRamfsInodes,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> simp [world]
  · intro m hm hd
    change m ∈ bootRamfsInodes c6iMetalLayout 1 at hm
    simp only [bootRamfsInodes,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> try contradiction
    simp only [world]
    decide
  · intro a ha b hb ne fa fb
    change a ∈ bootRamfsInodes c6iMetalLayout 1 at ha
    change b ∈ bootRamfsInodes c6iMetalLayout 1 at hb
    simp only [bootRamfsInodes,List.mem_cons,List.not_mem_nil,or_false] at ha hb
    rcases ha with rfl|rfl|rfl|rfl <;> try contradiction
    rcases hb with rfl|rfl|rfl|rfl <;> try contradiction

private theorem loadHeaders (bytes : ByteArray) (range : PhysRange) (n i : Nat) (r s : Ram) :
    (loadElf64Phdrs bytes range n i r).isSome =
      (loadElf64Phdrs bytes range n i s).isSome := by
  unfold loadElf64Phdrs
  split
  · dsimp only
    split
    · exact loadHeaders bytes range n (i+1) _ _
    split
    · rfl
    · exact loadHeaders bytes range n (i+1) _ _
  · rfl
termination_by n - i

theorem load_independent (bytes : ByteArray) (range : PhysRange) (r s : Ram) :
    (loadElf64 bytes range r).isSome = (loadElf64 bytes range s).isSome := by
  unfold loadElf64
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · rfl
  rw [Option.isSome_map,Option.isSome_map]
  exact loadHeaders _ _ _ _ _ _

private theorem loaded {a : KernelArtifact} (image : KernelImage a deploymentDestination)
    (m : Ram) : (loadElf64 a.kernelBytes c6iMetalLayout.kernelCode m).isSome = true := by
  obtain ⟨_,_,_,_,_,_,_,ram,load,_⟩ := image
  rw [load_independent _ _ _ {},load]
  rfl

private theorem installed {w : InitialWorld} {a : KernelArtifact}
    (layout : w.layout = c6iMetalLayout) (image : KernelImage a deploymentDestination)
    (e : PlatformEnv) (m : Ram) {d : BootNic}
    (reset : bootNic w.layout w.deviceMac w.nicMmioBase m = some d) :
    ∃ b, bootStateWithRam a w e m = some b := by
  have success : (loadElf64 a.kernelBytes w.layout.kernelCode d.ram).isSome = true := by
    rw [layout]
    exact loaded image d.ram
  obtain ⟨⟨mem,pc⟩,load⟩ := Option.isSome_iff_exists.mp success
  unfold bootStateWithRam
  rw [reset]
  dsimp only
  rw [load]
  exact ⟨_,rfl⟩

theorem booted {w : InitialWorld} (hw : w.ValidFor large.layout large.netCfg)
    (image : KernelImage large deploymentDestination) {e : PlatformEnv} (valid : EnvValid large.layout e) :
    ∃ b, Booted large w e b := by
  obtain ⟨b,boot⟩ := installed hw.1.layoutIsC6iMetal image e
    (Device.Boot.backing w.layout w.bootHandoff.byte) (Device.Boot.connect hw _)
  exact ⟨b,hw,valid,boot⟩

noncomputable def run (kernel : Kernel) (service : ByteArray) (ok : ValidUserElf service)
    (sig : SignalSchedule) : KernelRun :=
  let hb := booted (world_valid ok) kernel.egress.image platform_valid
  ⟨world service,platform,hb.choose,sig,hb.choose_spec⟩

end JobChannel.HTTPS.Agent.Witness
